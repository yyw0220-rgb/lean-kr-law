"""공개 패키지 무결성, Lean 증거 및 인용 결과를 임시 사본에서 재검증한다."""
from pathlib import Path, PurePosixPath
from tempfile import TemporaryDirectory
import hashlib
import json
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parent
ARCHIVE = ROOT / 'lean-kr-law-v1.1.zip'


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def run(cwd, *args):
    subprocess.run([sys.executable, '-X', 'utf8', *map(str, args)], cwd=cwd, check=True)


def main():
    for row in (ROOT / 'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        digest, name = row.split('  ', 1)
        require(Path(name).name == name, '잘못된 파일명')
        require(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest,
                f'배포 파일 변경 {name}')
    with TemporaryDirectory() as tmp:
        with zipfile.ZipFile(ARCHIVE) as archive:
            for name in archive.namelist():
                p = PurePosixPath(name)
                require(p.parts[0] == 'lean-kr-law' and '..' not in p.parts and '\\' not in name,
                        '잘못된 ZIP 경로')
            archive.extractall(tmp)
        project = Path(tmp) / 'lean-kr-law'
        run(project, 'tools/check_snapshot.py')
        run(project, 'tools/run_audit.py', 'official')
        run(project, 'tools/run_tests.py')
        run(project, 'tools/verify.py')
        run(project, 'tools/build_report.py')
        run(project, ROOT / 'make_single.py', project, Path(tmp) / 'KrLaw.lean')
        for generated, published in [(Path(tmp)/'KrLaw.lean', ROOT/'KrLaw.lean'),
                                     (project/'results/official/references.csv', ROOT/'references.csv')]:
            require(generated.read_bytes() == published.read_bytes(), f'재생성 결과 차이 {published.name}')
        def load(path):
            return json.loads((project / path).read_text(encoding='utf-8'))
        v = load('results/verification.json')
        t = load('results/parser_tests.json')
        o = load('results/official/summary.json')
        a = v['axiom_audit']
        require(v['status'] == 'passed' and v['theorem_count'] == a['audited_count'] == 164
                and (a['without_axioms'], a['with_axioms']) == (72, 92) and not a['unexpected_axioms']
                and v['mutations_rejected_for_expected_reason'] == v['mutation_controls_passed'] == 4,
                'Lean 검증 결과가 공개판과 다릅니다.')
        require(t['status'] == 'passed' and t['tests_run'] == 59 and t['skipped'] == 0,
                '파서 시험 결과가 공개판과 다릅니다.')
        require(o['articles'] == 1373 and o['lean_certificate_batches'] == 35
                and o['status_counts'] == {'present_in_snapshot':1076, 'unresolved_context':65, 'out_of_scope':5},
                '인용 집계가 공개판과 다릅니다.')
        print('PASS | 164 theorems | 59 parser tests | 4 controls | 4 mutations | 1,146 references')
        print('공식 인용 CSV와 통합 Lean 소스가 공개본과 바이트 단위로 일치합니다.')


if __name__ == '__main__':
    main()
