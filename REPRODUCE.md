# 재현 절차

자료 기준일 2026-12-08, 재검증일 2026-12-11. 이 문서는 배포 자료의 실제 실행 순서와 검증 경계를 설명한다. 결과 수치는 `REPORT.html`과 JSON 실행 기록을 기준으로 한다.

## 1. 환경

| 구성요소 | 고정값·조건 |
|---|---|
| Lean | `leanprover/lean4:v4.35.0` |
| 실제 검증 Lean 빌드 | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| 실제 검증 플랫폼 | Linux x86_64 |
| Python | 3.11 이상; 실제 버전은 `results/parser_tests.json` |
| Python 기본 실행 의존성 | 표준 라이브러리만 |
| 선택적 HTML 재추출 | `lxml==6.1.1` |
| Mathlib·외부 Lean 패키지 | 없음 |

[Lean 공식 설치 안내](https://lean-lang.org/install/manual/)에 따라 elan/Lean을 준비한다. elan을 사용하는 경우 프로젝트의 `lean-toolchain`을 읽어 해당 버전이 선택된다. 인터넷이 제한된 환경에서는 [공식 4.35.0 릴리스](https://github.com/leanprover/lean4/releases/tag/v4.35.0)의 해당 운영체제 바이너리를 별도 설치할 수 있다.

실제 받은 Linux 도구 패키지의 크기는 594,481,375바이트이며 SHA-256은 다음과 같다.

```text
7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d
```

실행 바이너리는 배포 프로젝트에 포함하지 않았다. Windows용 `run.ps1`은 준비했지만 Windows 실행 자체를 시험했다는 뜻은 아니다.

## 2. 공식 3법령 생성·검증

아래 명령은 `lean-kr-law` 폴더에서 실행한다. 기존 공식 추출 자료를 읽으므로 새 웹 수집이나 API 키가 필요하지 않다.

```text
python -X utf8 tools/run_audit.py official
python -X utf8 tools/run_tests.py
python -X utf8 tools/verify.py
python -X utf8 tools/build_report.py
```

PowerShell에서는 다음처럼 새로 압축을 푼 폴더로 이동할 수 있다.

```powershell
Set-Location ./lean-kr-law
.\run.ps1
```

스크립트 실행 정책 때문에 `run.ps1`이 실행되지 않으면 정책을 바꿀 필요 없이 위의 개별 Python 명령을 실행할 수 있다. 원본 미국 프로젝트의 폴더는 수정하지 않는다.

Lake가 PATH에 없을 때는 다음처럼 지정한다.

```text
python -X utf8 tools/verify.py --lake /absolute/path/to/lean-4.35.0-linux/bin/lake
```

`verify.py`가 실제로 실행하는 주요 동작은 다음과 같다.

- `lake build KrLaw`
- `lake env lean KrLaw/Audit.lean`
- 실제 인용 경로·조문 상태·의결 경계를 바꾼 정상 대조군 4개와 음성 변형 4개의 실행
- 각 음성 변형이 의도한 명제의 거짓 때문에 실패했는지 진단 비교
- 입력 소스의 검증 전후 SHA-256 비교

공식 생성 결과의 `lean_status`는 생성 단계까지만 나타낸다. 최종 상태는 `results/verification.json`의 `status=passed`, 전체 정리 수, 공리 감사, 변형 시험과 소스 해시로 판단한다. 164개 정리 중 1,076개 인용에 대응하는 것은 35개 배치의 확인 정리와 그 논리적 결론 70개다. 인용 수를 정리 수와 동일시하지 않는다.

## 3. 공식 HTML에서 다시 추출

기존 `data/official_articles.json`을 곧바로 덮어쓰기보다 임시 출력 위치를 정해 비교할 수 있다.

```text
python -m pip install -r requirements-extraction.txt
python -X utf8 tools/extract_official.py --raw-dir sources/official --out-dir _reextracted
```

`_reextracted/official_articles.json`을 기존 데이터와 바이트 단위 또는 SHA-256으로 비교한다. 최초 납품 과정에서 이 재추출은 실제 실행했고 바이트 동일성을 확인했다. `results/source_reproduction.json`이 그 기록이다. 원 HTML은 세 고정 시행본의 주된 조문 컨테이너를 대상으로 추출하고 시행예정 블록과 부칙을 구별한다.

이 과정은 법령 사이트를 새로 조회하지 않는다. 최신법으로 갱신하려면 새 공식 시행본·시행일·식별자를 확정하고 원문을 별도 취득한 뒤, 기존 원문과 버전을 구별해야 한다. 단순히 기존 파일명에 최신 본문을 덮어쓰면 이 배포본의 해시·검토 기록은 더 이상 유효하지 않다.

## 4. 대규모 공개 사본 탐색

입력 저장소는 배포 ZIP에 포함하지 않았다. 아래는 Git을 이용해 별도 경로 `_external/south-korea-law`를 준비하는 예다. 해당 경로가 이미 있으면 재클론하지 말고 목적에 맞는 별도 경로를 사용한다.

```text
git init _external/south-korea-law
git -C _external/south-korea-law fetch --depth=1 https://github.com/lexifina/south-korea-law.git 2153885f2f9ed386d079356fab71458b53a797ad
git -C _external/south-korea-law checkout --detach 2153885f2f9ed386d079356fab71458b53a797ad
python -X utf8 tools/run_audit.py corpus --source _external/south-korea-law
python -X utf8 tools/audit_corpus_inventory.py _external/south-korea-law data/corpus_inventory.json --as-of 2026-12-08
python -X utf8 tools/relative_reference_scan.py --source _external/south-korea-law --references results/exploratory/references.jsonl.gz --output results/relative_reference_candidates.json
python -X utf8 tools/build_report.py
```

공개판에는 외부 사본의 대량 발췌가 포함된 두 gzip 파일을 넣지 않았다. 위 절차로 재생성한 다음 python -X utf8 tools/check_snapshot.py --streams 명령으로 압축 해제한 두 스트림의 SHA-256을 대조한다. 원본의 줄 끝이 바뀌지 않도록 Linux 환경 또는 Git의 autocrlf 변환을 끈 새 사본을 권한다.

전체 스캔은 추적된 `art-*.md` 207,672개를 대상으로 한다. 혼합 본문 168개 `text.md`는 제외한다. 동일 `lsId` 중복, 역사법령, 2차 출처, 서로 다른 시행시점이 섞인 입력이므로 이를 현행 한국법 전체의 오류 통계로 사용해서는 안 된다.

`relative_reference_scan.py`는 전체 인용 스트림을 끝까지 읽어 `전+정수+조`인 77개 토큰을 검사한다. 현재 조문 순서상 앞 N개와 직전 기본 조문 번호 N개를 비교한다. 번호 누락·가지번호 출발 등 불완전성은 별도 분류하며, 두 해석 중 법적 정답을 자동 선택하지 않는다. 민법 제53조는 알려진 문제의 양성 대조군이다.

`build_report.py`는 상대 인용 결과에 기록된 입력 해시가 현재 대규모 인용 파일과 같은지 확인한다. 대규모 스캔만 새로 실행하고 상대 인용 검사를 생략하면 보고서 생성을 멈추도록 했다.

## 5. 산출물과 허용되는 차이

| 산출물 | 재실행 시 확인할 사항 |
|---|---|
| 공식 JSON·Lean 소스 | 동일 원문·동일 파서·동일 보정이면 내용 일치 |
| 인용 CSV·JSONL | 행 수, 상태별 합계, 개별 대상·원문 일치 |
| 탐색 summary | 스캔 시간은 달라질 수 있음; 입력 커밋·정규화 내용·집계를 비교 |
| gzip | 압축 메타데이터와 실행 구현에 따라 바이트가 달라질 수 있음; 해당 실행의 해시를 상대 인용 검사에 전달 |
| verification.json·로그 | 실행시각·환경경로·시간은 달라질 수 있음; 실제 exit code·정리·공리·변형 거부 사유 확인 |
| 파서 시험 | `python -X utf8 tools/run_tests.py`로 시험·현재 소스 해시·로그·JSON을 함께 갱신; 표준 unittest 직접 실행도 가능 |
| REPORT.html | 보존된 결과 파일을 읽어 생성; 법령의 실시간 갱신 기능 없음 |

59개 회귀시험에는 독립적으로 정한 합성 경계 사례와 공식 조문 정답 사례가 들어 있다. 전체 한국법 인용에 대한 통계적 정확도 평가가 아니다. 주관적 검토 점수와 시험 통과율을 알고리즘의 성공확률로 해석하지 않는다.

## 6. 배포 무결성 확인

최초 압축 해제 직후 python -X utf8 tools/check_snapshot.py 명령을 실행한다. 실행 로그의 절대경로는 상대경로나 명령명으로 바꿨다. 실행시각과 판정은 유지했다. 검증을 다시 실행하면 로그가 변하므로 원본별 해시 검사는 실행 전에 한다.

`RELEASE_MANIFEST.json`은 배포 파일별 크기와 SHA-256을 기록한다. 파일을 변경한 뒤 같은 검증 결과가 유지된다고 주장하지 않는다. 본문·보정·Lean 파일 변경 후에는 생성·시험·검증을 다시 실행한다.

`tools/package_release.py --output-dir <새 출력 폴더>`로 보고서·공식 인용 CSV·프로젝트 ZIP을 만들 수 있다. 이미 존재하는 동일 이름의 배포물을 덮어쓰지 않는다. 새 배포에서는 원문·공식자료의 기준일을 다시 정하고 보고서 버전을 갱신해야 한다.
