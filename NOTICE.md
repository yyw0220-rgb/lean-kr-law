# 출처와 배포 범위

## 재사용 코드

미국 원본: `lexifina/lean-us-law`, 고정 커밋 `9f8e368526c7a6db4af7a6f9f699249053ca071f`.

- 출처: https://github.com/lexifina/lean-us-law
- 원본 `UsLaw/Kernel/Basic.lean`은 `third_party/Basic.lean.original`에 보존했다.
- 원본의 CC0-1.0 고지는 `third_party/lean-us-law-LICENSE`에 보존했다.
- 한국판은 한국식 번호·항목 구조와 표시상 존재 상태를 별도로 구현한다. 원본의 의미론 전체를 그대로 복제한 것은 아니다.
- 새로 작성한 코드·검토 문서의 공개 배포 라이선스는 이번 작업에서 별도로 지정하지 않았다.

## 한국법 공개 사본

`lexifina/south-korea-law`, 고정 커밋 `2153885f2f9ed386d079356fab71458b53a797ad`를 탐색 입력으로 사용했다. [출처](https://github.com/lexifina/south-korea-law)

전체 Git 저장소와 대규모 인용·후보 스트림 2개는 공개 ZIP에서 제외하고, 재현 명령과 커밋, 생성 결과의 출처·경로·내용 해시를 제공한다. 원본 자체가 설명하는 2차 자료 혼입·시점·별표·서식·헌법재판 주석의 한계가 존재한다.

## 공식 법령·결정 자료

선정 법령의 원문과 법령 개정문은 국가법령정보센터에서 수집했고 시행본·공식 URL·식별자·SHA-256을 기록했다. 헌법재판소의 공식 미개정 법령 목록과 선정한 두 결정의 공식 요약을 참조했다. 결정의 출처와 대상 조항은 검토 문서 및 데이터에 기록했다. 법령·결정 요약을 수집했다는 사실과 그 모든 법적 효과를 독립 검토했다는 주장은 구별한다.

## 선행 연구 문헌

김명수 외, 『글로벌스탠더드에 맞는 민법개정방안 연구(I)』, 연구총서 24-B-18, 한국형사·법무정책연구원, 2024-12-31, ISBN 979-11-94631-11-8, 59쪽 및 각주 143을 확인했다.

- 원문: https://www.kicj.re.kr/boardDownload.es?bid=0029&list_no=16467&seq=1
- 관련 위치: 인쇄 59쪽 / PDF 75면
- 원 PDF SHA-256: `cada126fa0ca2095fa2c93632e44220d2372595cf477a2c5d1327238e68dcd2e`
- PDF 전체를 배포하지 않는다. 보고서에는 짧은 요약과 서지·출처·확인 위치를 제공한다.
- 민법 제53조 문제에 관한 기존 지적은 선행 연구에 귀속하며 최초 발견으로 표시하지 않는다.

## 포함하지 않은 자료

Lean 실행 바이너리, 대규모 외부 Git 저장소, 빌드 캐시, 컴파일 산출물, 연구보고서 PDF 전체는 배포 ZIP에서 제외한다. 수집을 위한 일회성 접속 토큰·자격증명은 배포 대상이 아니다.

## 공개본의 출처 구분

- [미국 원본 고지](https://github.com/lexifina/lean-us-law/blob/9f8e368526c7a6db4af7a6f9f699249053ca071f/LICENSE)와 [한국 사본 고지](https://github.com/lexifina/south-korea-law/blob/2153885f2f9ed386d079356fab71458b53a797ad/LICENSE)의 적용 대상을 구분한다. 일부 한국 사본은 [legalize-kr](https://github.com/legalize-kr/legalize-kr)의 자료를 거쳤다. 해당 저장소의 메타데이터와 법령 자체의 권리관계를 동일시하지 않는다.
- 공식 출처는 [국가법령정보센터](https://www.law.go.kr)와 [헌법재판소](https://www.ccourt.go.kr/site/kor/ex/bbs/List.do?cbIdx=1111)이다. [국가법령정보센터 저작권 정책](https://law.go.kr/LSW/legalCopyright.do?menuId=803&subMenuId=79)과 [헌법재판소 저작권 정책](https://www.ccourt.go.kr/site/kor/07/10704000000002020100509.jsp)을 함께 참조한다.
- 해설과 번역은 참고자료로만 사용했다. 생성·검토 과정에서 AI를 사용했다. 외부 자료 제공자가 연구를 승인했거나 독립된 전문가가 모든 보정의 타당성을 보증한다는 의미는 없다.
