#!/usr/bin/env python3
"""lean-kr-law의 모듈을 독립 실행용 Lean 파일 하나로 묶는다.

Python 3.10+ 표준 라이브러리만 사용한다.
    python make_single.py PROJECT OUTPUT
    python make_single.py PROJECT KrLaw.lean --verify

--verify는 PATH에 있는 Lean과 Lake로 두 소스의 깨끗한 사본을 각각 실행한다.
결과는 출력 파일 옆에 comparison.json과 axioms.log로 남긴다. 입력 프로젝트의
소스나 빌드 캐시는 건드리지 않는다.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


IMPORT = re.compile(rb"import ([A-Za-z0-9_.]+)\r?\n")
AUDIT = re.compile(rb"(?m)^#print axioms ([A-Za-z0-9_.']+)\r?$")
THEOREM = re.compile(rb"(?m)^(?:theorem|lemma) ([A-Za-z0-9_.']+)\b")
REPORT = re.compile(
    r"^'([A-Za-z0-9_.']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$"
)
NOTICE = "third_party/lean-us-law-LICENSE"
CONFIG = ("lakefile.toml", "lean-toolchain")
EXPECTED = 164


def split_header(raw: bytes) -> tuple[list[str], bytes]:
    """현재 프로젝트의 첫 연속 import 문만 분리한다. 본문은 바이트 그대로 둔다."""
    imports = []
    pos = 0
    while match := IMPORT.match(raw, pos):
        imports.append(match[1].decode("ascii"))
        pos = match.end()
    body = raw[pos:]
    if re.search(rb"(?m)^(?:import|public import|prelude|module)\b", body):
        raise ValueError("이 버전의 생성기가 지원하지 않는 모듈 머리말입니다.")
    return imports, body


def collect(project: Path) -> dict[str, bytes]:
    files: dict[str, bytes] = {}
    visiting: set[str] = set()

    def visit(module: str) -> None:
        if module == "Std":
            return
        if not re.fullmatch(r"KrLaw(?:\.[A-Za-z0-9_]+)*", module):
            raise ValueError(f"외부 모듈을 한 파일에 포함할 수 없습니다. {module}")
        relative = module.replace(".", "/") + ".lean"
        if relative in files:
            return
        if module in visiting:
            raise ValueError(f"순환 import가 있습니다. {module}")
        visiting.add(module)
        raw = (project / relative).read_bytes()
        imports, _ = split_header(raw)
        for dependency in imports:
            visit(dependency)
        files[relative] = raw
        visiting.remove(module)

    visit("KrLaw")
    visit("KrLaw.Audit")
    # 부분 감사는 종합 감사에 포함된 명령만 가지므로 중복 출력하지 않는다.
    partial = "KrLaw/SemanticAudit.lean"
    for path in sorted((project / "KrLaw").rglob("*.lean")):
        relative = path.relative_to(project).as_posix()
        if relative in files:
            continue
        raw = path.read_bytes()
        if (relative != partial or THEOREM.search(raw)
                or not set(AUDIT.findall(raw)) <= set(AUDIT.findall(files["KrLaw/Audit.lean"]))):
            raise ValueError(f"포함되지 않은 모듈을 확인하십시오. {relative}")
    return files


def combine(project: Path, files: dict[str, bytes]) -> tuple[bytes, list[dict], list[str]]:
    names = [name.decode("ascii") for name in AUDIT.findall(files["KrLaw/Audit.lean"])]
    count = sum(len(THEOREM.findall(src)) for src in files.values())
    if count != len(set(names)) or len(names) != count or count != EXPECTED:
        raise ValueError("원본 명명 정리 수와 종합 감사 명령 수를 확인하십시오.")
    header = f"""import Std

/-!
# 한국법 Lean 검증 예제

Lean 4.35.0에서 이 파일 하나로 실행할 수 있다. 명령은 `lean KrLaw.lean`이다.
아래 {count}개 정리는 선택한 구조와 의미 모델에 관해 증명한다.
법문 해석의 정당성, 특정 사건의 결론 또는 법체계 전체의 무모순성을 보장하지 않는다.

생성기 make_single.py는 lean-kr-law의 KrLaw.lean과 KrLaw/Audit.lean을 따라
의존하는 모듈을 순서대로 묶었다. 파일별 주석의 SHA-256은 import를 포함한 원본 기준이다.
모듈별 import는 첫 줄의 표준 라이브러리 및 앞선 정의로 대체했고 옵션은 section에 한정했다.
KrLaw/SemanticAudit.lean의 부분 감사는 종합 감사에 포함되므로 한 번만 실행한다.

KrLaw/Kernel/References.lean의 원형은 lexifina/lean-us-law의 UsLaw/Kernel/Basic.lean이다.
https://github.com/lexifina/lean-us-law/blob/9f8e368526c7a6db4af7a6f9f699249053ca071f/UsLaw/Kernel/Basic.lean
파일 끝의 CC0 1.0 고지는 이 재사용 원본에 관한 것이다. 한국판의 새 코드에
별도의 공개 배포 라이선스를 부여하지 않는다.
-/
"""
    output = bytearray(header.encode())
    records = []
    for relative, raw in files.items():
        imports, body = split_header(raw)
        output.extend(f"\n-- 원본 {relative}\n-- SHA-256 {digest(raw)}\nsection\n".encode())
        start = len(output)
        output.extend(body)
        records.append({
            "source": relative, "sha256": digest(raw), "imports": imports,
            "theorems": len(THEOREM.findall(body)), "body_sha256": digest(body),
            "body_byte_start": start, "body_byte_end_exclusive": len(output),
        })
        output.extend(b"\nend\n")
    license_text = (project / NOTICE).read_bytes()
    if b"CC0 1.0 Universal" not in license_text or b"-/" in license_text or b"/-" in license_text:
        raise ValueError("원본의 CC0 고지를 확인하십시오.")
    output.extend(f"\n-- 원본 {NOTICE}\n-- SHA-256 {digest(license_text)}\n/-\n".encode())
    output.extend(license_text)
    output.extend(b"\n-/\n")
    return bytes(output), records, names


def read_audit(text: str, names: list[str]) -> dict[str, list[str]]:
    actual: dict[str, list[str]] = {}
    for line in text.splitlines():
        m = REPORT.fullmatch(line)
        if not m:
            if line.strip():
                raise ValueError(f"예상하지 않은 Lean 출력입니다. {line[:200]}")
            continue
        if m[1] in actual:
            raise ValueError(f"중복 공리 출력입니다. {m[1]}")
        actual[m[1]] = sorted(m[2].split(", ")) if m[2] else []
    if list(actual) != names:
        raise ValueError("정리명 또는 감사 명령의 순서가 일치하지 않습니다.")
    return actual


def run(directory: Path, *command: str) -> str:
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    result = subprocess.run(command, cwd=directory, env=env, encoding="utf-8",
                            capture_output=True, timeout=600)
    if result.returncode:
        raise RuntimeError(" ".join(command) + "\n" + result.stdout[-3000:] + result.stderr[-3000:])
    if command[0] == "lake" and command[1] == "build":
        return result.stdout + result.stderr
    if result.stderr.strip():
        raise RuntimeError(result.stderr[-3000:])
    return result.stdout


def verify(project: Path, output: Path, files: dict[str, bytes],
           records: list[dict], names: list[str]) -> None:
    bundled = output.read_bytes()
    for record in records:
        body = bundled[record["body_byte_start"]:record["body_byte_end_exclusive"]]
        original = (project / record["source"]).read_bytes()
        if digest(original) != record["sha256"] or body != split_header(original)[1]:
            raise ValueError(f"원문 본문이 다릅니다. {record['source']}")
    if (project / NOTICE).read_bytes() not in bundled:
        raise ValueError("CC0 원문이 누락되었습니다.")
    configs = {name: (project / name).read_bytes() for name in CONFIG}
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        source, single = Path(tmp) / "modules", Path(tmp) / "single"
        for folder in (source, single):
            folder.mkdir()
            for relative, content in configs.items():
                (folder / relative).write_bytes(content)
        for relative, content in files.items():
            dest = source / relative
            dest.parent.mkdir(exist_ok=True, parents=True)
            dest.write_bytes(content)
        (single / "KrLaw.lean").write_bytes(bundled)
        lean = run(single, "lean", "--version").strip()
        lake = run(single, "lake", "--version").strip()
        expected_version = configs["lean-toolchain"].decode().strip().split(":v")[-1]
        if f"version {expected_version}," not in lean:
            raise ValueError("Lean 버전이 원본 고정 버전과 다릅니다.")
        run(source, "lake", "build")
        original_log = run(source, "lake", "env", "lean", "KrLaw/Audit.lean")
        single_log = run(single, "lean", "KrLaw.lean")
        original_audit = read_audit(original_log, names)
        single_audit = read_audit(single_log, names)
        if original_audit != single_audit or original_log != single_log:
            raise ValueError("두 실행에서 정리별 공리 출력이 다릅니다.")
        run(single, "lake", "build")
    axioms = sorted({a for items in single_audit.values() for a in items})
    if set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError("예상 밖의 공리 의존성이 있습니다.")
    no_axioms = sum(not items for items in single_audit.values())
    result = {
        "status": "passed", "lean": lean, "lake": lake,
        "scope": "선택한 Lean 원문 본문과 실행 결과를 비교했다. 법률 해석의 정확성은 별도 문제다.",
        "clean_builds": True, "project_commands": ["lake build", "lake env lean KrLaw/Audit.lean"],
        "standalone_commands": ["lean KrLaw.lean", "lake build"],
        "standalone_sha256": digest(bundled),
        "generator_sha256": digest(Path(__file__).read_bytes()),
        "config_sha256": {name: digest(data) for name, data in configs.items()},
        "upstream_cc0_sha256": digest((project / NOTICE).read_bytes()),
        "upstream_cc0_verbatim": True, "all_module_bodies_verbatim_except_imports": True,
        "source_modules": records, "theorems": len(names),
        "theorems_without_axioms": no_axioms, "theorems_with_axioms": len(names) - no_axioms,
        "axioms": axioms, "all_theorem_names_and_dependencies_equal": True,
        "audit_output_identical": True, "project_audit_sha256": digest(original_log.encode()),
        "standalone_audit_sha256": digest(single_log.encode()),
    }
    (output.parent / "axioms.log").write_bytes(single_log.encode())
    (output.parent / "comparison.json").write_bytes(
        (json.dumps(result, ensure_ascii=False, indent=2) + "\n").encode())
    print(f"정리 {len(names)}개 공리 출력 일치, 무공리 {no_axioms}개, 두 빌드 통과")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("project", type=Path, help="다중 모듈 프로젝트 디렉터리")
    parser.add_argument("output", type=Path, help="생성할 단일 .lean 파일")
    parser.add_argument("--verify", action="store_true", help="원본과 단일 파일을 각각 빌드하고 비교")
    args = parser.parse_args()
    project, output = args.project.resolve(), args.output.resolve()
    if output.suffix != ".lean" or output == project / "KrLaw.lean" or output.is_relative_to(project / "KrLaw"):
        parser.error("원본 모듈과 겹치지 않는 새 .lean 출력 경로를 지정하십시오.")
    files = collect(project)
    bundled, records, names = combine(project, files)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(bundled)
    print(f"{output.name} 생성 완료. SHA-256 {digest(bundled)}")
    if args.verify:
        verify(project, output, files, records, names)


if __name__ == "__main__":
    main()
