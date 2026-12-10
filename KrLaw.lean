import Std

/-!
# 한국법 Lean 검증 예제

Lean 4.35.0에서 이 파일 하나로 실행할 수 있다. 명령은 `lean KrLaw.lean`이다.
아래 164개 정리는 선택한 구조와 의미 모델에 관해 증명한다.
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

-- 원본 KrLaw/Kernel/References.lean
-- SHA-256 b7dd184dc3892f475d44a8f0bd7c5bc4cdf1fae443b333225b43f0293aa5953d
section
/-!
# 한국 본문 색인과 인용 증거

lexifina/lean-us-law 9f8e368526c7a6db4af7a6f9f699249053ca071f의
UsLaw/Kernel/Basic.lean(CC0)을 한국 자료 판정명에 맞게 수정했다.
`present`는 선택한 공식 본문 색인에서 삭제표시 없이 수록되었음을 뜻한다.
위헌결정, 경과조치, 법적 적용가능성, 인용 파서의 정확성은 이 정리의 결론이 아니다.
`available`과 `Ref.ok`는 그 제한된 자료구조의 존재·상태만 검사한다.
-/

namespace KrLaw.Structure

/-- Status of a provision, as the official compilers record it (OLRC for the Code, the Office of the Federal
Register for the CFR). -/
inductive Status where
  | present | deleted | future | unknown
  deriving DecidableEq, Repr, Inhabited

/-- A section of the Code or of the CFR (or a CFR appendix, or a unit of the Constitution): its identifier, its status,
and every subdivision below it as a path ("b/1/A" is (b)(1)(A)) with its status (a subdivision under one not in force
counts as not in force). -/
structure Sec where
  id : String
  status : Status
  subs : List (String × Status)
  deriving Repr, Inhabited

namespace Sec

/-- The subdivision `path` exists ("" is the section itself). -/
def has (s : Sec) (path : String) : Bool :=
  path == "" || s.subs.any (fun x => x.1 == path)

/-- The subdivision `path` exists and is in force. -/
def live (s : Sec) (path : String) : Bool :=
  s.status == .present && (path == "" || s.subs.any (fun x => x.1 == path && x.2 == .present))

/-- How many subdivisions carry the designation path `path` (two means a duplicate designation). -/
def count (s : Sec) (path : String) : Nat :=
  (s.subs.filter (fun x => x.1 == path)).length

theorem live_has {s : Sec} {p : String} (h : s.live p = true) : s.has p = true := by
  unfold live at h
  unfold has
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h ⊢
  obtain ⟨_, h | ⟨x, hx, hx2⟩⟩ := h
  · exact Or.inl h
  · exact Or.inr ⟨x, hx, hx2.1⟩

end Sec

/-- The entry at position `i` (from 0). -/
def nth : List (String × Status) → Nat → Option (String × Status)
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n

theorem nth_mem : ∀ (l : List (String × Status)) (i : Nat) (x : String × Status), nth l i = some x → x ∈ l
  | [], _, _, h => by simp [nth] at h
  | y :: ys, 0, x, h => by
      simp only [nth, Option.some.injEq] at h
      subst h
      exact List.mem_cons.2 (Or.inl rfl)
  | y :: ys, i + 1, x, h => by
      simp only [nth] at h
      exact List.mem_cons.2 (Or.inr (nth_mem ys i x h))

/-- A place in the law: a section, a subdivision path ("" for the section itself), and where that path sits in the
section's list (`none` for the section itself). -/
structure Loc where
  sec : Sec
  path : String
  idx : Option Nat
  deriving Repr, Inhabited

namespace Loc

/-- The place exists: the section itself, or the subdivision found at its position. -/
def valid (l : Loc) : Bool :=
  match l.idx with
  | none => l.path == ""
  | some i =>
    match nth l.sec.subs i with
    | some x => x.1 == l.path
    | none => false

/-- The place exists and is in force. -/
def available (l : Loc) : Bool :=
  l.sec.status == .present &&
  match l.idx with
  | none => l.path == ""
  | some i =>
    match nth l.sec.subs i with
    | some x => x.1 == l.path && x.2 == .present
    | none => false

theorem valid_has {l : Loc} (h : l.valid = true) : l.sec.has l.path = true := by
  obtain ⟨s, p, i⟩ := l
  cases i with
  | none =>
    simp only [valid, beq_iff_eq] at h
    simp [Sec.has, h]
  | some i =>
    simp only [valid] at h
    cases hx : nth s.subs i with
    | none => simp [hx] at h
    | some x =>
      simp only [hx, beq_iff_eq] at h
      simp only [Sec.has, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      exact Or.inr ⟨x, nth_mem _ _ _ hx, h⟩

theorem available_live {l : Loc} (h : l.available = true) : l.sec.live l.path = true := by
  obtain ⟨s, p, i⟩ := l
  simp only [available, Bool.and_eq_true] at h
  obtain ⟨hs, h⟩ := h
  cases i with
  | none =>
    simp only [beq_iff_eq] at h
    simp only [Sec.live, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs ⊢
    exact ⟨hs, Or.inl h⟩
  | some i =>
    cases hx : nth s.subs i with
    | none => simp [hx] at h
    | some x =>
      simp only [hx, Bool.and_eq_true, beq_iff_eq] at h
      simp only [Sec.live, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hs ⊢
      exact ⟨hs, Or.inr ⟨x, nth_mem _ _ _ hx, h⟩⟩

end Loc

/-- A cross-reference read from the words of `src` to `dst`. -/
structure Ref where
  src : Loc
  dst : Loc
  deriving Repr, Inhabited

/-- A reference is sound when the citing subdivision exists and the cited one exists and is in force. -/
def Ref.ok (r : Ref) : Bool := r.src.valid && r.dst.available

theorem Ref.ok_sound {r : Ref} (h : r.ok = true) :
    r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := by
  simp only [Ref.ok, Bool.and_eq_true] at h
  exact ⟨Loc.valid_has h.1, Loc.available_live h.2⟩

theorem Ref.all_sound {rs : List Ref} (h : rs.all Ref.ok = true) :
    ∀ r ∈ rs, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := by
  intro r hr
  exact Ref.ok_sound (List.all_eq_true.1 h r hr)

end KrLaw.Structure

end

-- 원본 KrLaw/Generated/Structure.lean
-- SHA-256 e3c8beb7e29c32bdf9293755a8f67eed62eab559419b1a5643701e30e45b5aa5
section

/-! 자동생성. 공식 JSON의 조문 색인만 부호화한다. 원문·해석 정확성은 별도 점검한다. -/

namespace KrLaw.Generated
open KrLaw.Structure

def sourceJsonSha256 : String := "91841c896ca9c5287b0343fd76d3ca322c82eb1a5b2fbf1681c13d278e9e2430"

-- 대한민국헌법; 선택한 본문 시행일 1988-02-25; https://www.law.go.kr/LSW/lsInfoP.do?lsiSeq=61603&efYd=19880225

def constitution_a1 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/1", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a2 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/2", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a3 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/3", .present, [("p/1", .present)]⟩

def constitution_a4 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/4", .present, [("p/1", .present)]⟩

def constitution_a5 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/5", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a6 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/6", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a7 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/7", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a8 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/8", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def constitution_a9 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/9", .present, [("p/1", .present)]⟩

def constitution_a10 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/10", .present, [("p/1", .present)]⟩

def constitution_a11 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/11", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a12 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/12", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present), ("p/6", .present), ("p/7", .present)]⟩

def constitution_a13 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/13", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a14 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/14", .present, [("p/1", .present)]⟩

def constitution_a15 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/15", .present, [("p/1", .present)]⟩

def constitution_a16 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/16", .present, [("p/1", .present)]⟩

def constitution_a17 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/17", .present, [("p/1", .present)]⟩

def constitution_a18 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/18", .present, [("p/1", .present)]⟩

def constitution_a19 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/19", .present, [("p/1", .present)]⟩

def constitution_a20 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/20", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a21 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/21", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def constitution_a22 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/22", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a23 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/23", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a24 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/24", .present, [("p/1", .present)]⟩

def constitution_a25 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/25", .present, [("p/1", .present)]⟩

def constitution_a26 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/26", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a27 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/27", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present)]⟩

def constitution_a28 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/28", .present, [("p/1", .present)]⟩

def constitution_a29 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/29", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a30 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/30", .present, [("p/1", .present)]⟩

def constitution_a31 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/31", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present), ("p/6", .present)]⟩

def constitution_a32 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/32", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present), ("p/6", .present)]⟩

def constitution_a33 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/33", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a34 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/34", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present), ("p/6", .present)]⟩

def constitution_a35 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/35", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a36 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/36", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a37 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/37", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a38 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/38", .present, [("p/1", .present)]⟩

def constitution_a39 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/39", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a40 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/40", .present, [("p/1", .present)]⟩

def constitution_a41 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/41", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a42 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/42", .present, [("p/1", .present)]⟩

def constitution_a43 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/43", .present, [("p/1", .present)]⟩

def constitution_a44 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/44", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a45 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/45", .present, [("p/1", .present)]⟩

def constitution_a46 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/46", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a47 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/47", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a48 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/48", .present, [("p/1", .present)]⟩

def constitution_a49 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/49", .present, [("p/1", .present)]⟩

def constitution_a50 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/50", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a51 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/51", .present, [("p/1", .present)]⟩

def constitution_a52 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/52", .present, [("p/1", .present)]⟩

def constitution_a53 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/53", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present), ("p/6", .present), ("p/7", .present)]⟩

def constitution_a54 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/54", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/3/i/1", .present), ("p/3/i/2", .present), ("p/3/i/3", .present)]⟩

def constitution_a55 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/55", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a56 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/56", .present, [("p/1", .present)]⟩

def constitution_a57 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/57", .present, [("p/1", .present)]⟩

def constitution_a58 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/58", .present, [("p/1", .present)]⟩

def constitution_a59 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/59", .present, [("p/1", .present)]⟩

def constitution_a60 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/60", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a61 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/61", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a62 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/62", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a63 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/63", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a64 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/64", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def constitution_a65 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/65", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def constitution_a66 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/66", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def constitution_a67 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/67", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present)]⟩

def constitution_a68 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/68", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a69 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/69", .present, [("p/1", .present)]⟩

def constitution_a70 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/70", .present, [("p/1", .present)]⟩

def constitution_a71 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/71", .present, [("p/1", .present)]⟩

def constitution_a72 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/72", .present, [("p/1", .present)]⟩

def constitution_a73 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/73", .present, [("p/1", .present)]⟩

def constitution_a74 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/74", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a75 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/75", .present, [("p/1", .present)]⟩

def constitution_a76 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/76", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present)]⟩

def constitution_a77 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/77", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present)]⟩

def constitution_a78 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/78", .present, [("p/1", .present)]⟩

def constitution_a79 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/79", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a80 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/80", .present, [("p/1", .present)]⟩

def constitution_a81 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/81", .present, [("p/1", .present)]⟩

def constitution_a82 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/82", .present, [("p/1", .present)]⟩

def constitution_a83 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/83", .present, [("p/1", .present)]⟩

def constitution_a84 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/84", .present, [("p/1", .present)]⟩

def constitution_a85 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/85", .present, [("p/1", .present)]⟩

def constitution_a86 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/86", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a87 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/87", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def constitution_a88 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/88", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a89 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/89", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present), ("p/1/i/5", .present), ("p/1/i/6", .present), ("p/1/i/7", .present), ("p/1/i/8", .present), ("p/1/i/9", .present), ("p/1/i/10", .present), ("p/1/i/11", .present), ("p/1/i/12", .present), ("p/1/i/13", .present), ("p/1/i/14", .present), ("p/1/i/15", .present), ("p/1/i/16", .present), ("p/1/i/17", .present)]⟩

def constitution_a90 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/90", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a91 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/91", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a92 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/92", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a93 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/93", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a94 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/94", .present, [("p/1", .present)]⟩

def constitution_a95 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/95", .present, [("p/1", .present)]⟩

def constitution_a96 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/96", .present, [("p/1", .present)]⟩

def constitution_a97 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/97", .present, [("p/1", .present)]⟩

def constitution_a98 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/98", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a99 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/99", .present, [("p/1", .present)]⟩

def constitution_a100 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/100", .present, [("p/1", .present)]⟩

def constitution_a101 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/101", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a102 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/102", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a103 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/103", .present, [("p/1", .present)]⟩

def constitution_a104 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/104", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a105 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/105", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def constitution_a106 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/106", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a107 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/107", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a108 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/108", .present, [("p/1", .present)]⟩

def constitution_a109 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/109", .present, [("p/1", .present)]⟩

def constitution_a110 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/110", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def constitution_a111 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/111", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present), ("p/1/i/5", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def constitution_a112 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/112", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a113 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/113", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a114 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/114", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present), ("p/6", .present), ("p/7", .present)]⟩

def constitution_a115 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/115", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a116 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/116", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a117 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/117", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a118 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/118", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a119 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/119", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a120 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/120", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a121 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/121", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a122 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/122", .present, [("p/1", .present)]⟩

def constitution_a123 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/123", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present)]⟩

def constitution_a124 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/124", .present, [("p/1", .present)]⟩

def constitution_a125 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/125", .present, [("p/1", .present)]⟩

def constitution_a126 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/126", .present, [("p/1", .present)]⟩

def constitution_a127 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/127", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def constitution_a128 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/128", .present, [("p/1", .present), ("p/2", .present)]⟩

def constitution_a129 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/129", .present, [("p/1", .present)]⟩

def constitution_a130 : Sec :=
  ⟨"kr/constitution/1988-02-25/article/130", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

-- 민법; 선택한 본문 시행일 2026-03-17; https://www.law.go.kr/LSW/lsInfoP.do?lsiSeq=284415&efYd=20260317

def civil_a1 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1", .present, [("p/1", .present)]⟩

def civil_a2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/2", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a3 : Sec :=
  ⟨"kr/civil/2026-03-17/article/3", .present, [("p/1", .present)]⟩

def civil_a4 : Sec :=
  ⟨"kr/civil/2026-03-17/article/4", .present, [("p/1", .present)]⟩

def civil_a5 : Sec :=
  ⟨"kr/civil/2026-03-17/article/5", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a6 : Sec :=
  ⟨"kr/civil/2026-03-17/article/6", .present, [("p/1", .present)]⟩

def civil_a7 : Sec :=
  ⟨"kr/civil/2026-03-17/article/7", .present, [("p/1", .present)]⟩

def civil_a8 : Sec :=
  ⟨"kr/civil/2026-03-17/article/8", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a9 : Sec :=
  ⟨"kr/civil/2026-03-17/article/9", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a10 : Sec :=
  ⟨"kr/civil/2026-03-17/article/10", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def civil_a11 : Sec :=
  ⟨"kr/civil/2026-03-17/article/11", .present, [("p/1", .present)]⟩

def civil_a12 : Sec :=
  ⟨"kr/civil/2026-03-17/article/12", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a13 : Sec :=
  ⟨"kr/civil/2026-03-17/article/13", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def civil_a14 : Sec :=
  ⟨"kr/civil/2026-03-17/article/14", .present, [("p/1", .present)]⟩

def civil_a14_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/14_2", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a14_3 : Sec :=
  ⟨"kr/civil/2026-03-17/article/14_3", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a15 : Sec :=
  ⟨"kr/civil/2026-03-17/article/15", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a16 : Sec :=
  ⟨"kr/civil/2026-03-17/article/16", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a17 : Sec :=
  ⟨"kr/civil/2026-03-17/article/17", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a18 : Sec :=
  ⟨"kr/civil/2026-03-17/article/18", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a19 : Sec :=
  ⟨"kr/civil/2026-03-17/article/19", .present, [("p/1", .present)]⟩

def civil_a20 : Sec :=
  ⟨"kr/civil/2026-03-17/article/20", .present, [("p/1", .present)]⟩

def civil_a21 : Sec :=
  ⟨"kr/civil/2026-03-17/article/21", .present, [("p/1", .present)]⟩

def civil_a22 : Sec :=
  ⟨"kr/civil/2026-03-17/article/22", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a23 : Sec :=
  ⟨"kr/civil/2026-03-17/article/23", .present, [("p/1", .present)]⟩

def civil_a24 : Sec :=
  ⟨"kr/civil/2026-03-17/article/24", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def civil_a25 : Sec :=
  ⟨"kr/civil/2026-03-17/article/25", .present, [("p/1", .present)]⟩

def civil_a26 : Sec :=
  ⟨"kr/civil/2026-03-17/article/26", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a27 : Sec :=
  ⟨"kr/civil/2026-03-17/article/27", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a28 : Sec :=
  ⟨"kr/civil/2026-03-17/article/28", .present, [("p/1", .present)]⟩

def civil_a29 : Sec :=
  ⟨"kr/civil/2026-03-17/article/29", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a30 : Sec :=
  ⟨"kr/civil/2026-03-17/article/30", .present, [("p/1", .present)]⟩

def civil_a31 : Sec :=
  ⟨"kr/civil/2026-03-17/article/31", .present, [("p/1", .present)]⟩

def civil_a32 : Sec :=
  ⟨"kr/civil/2026-03-17/article/32", .present, [("p/1", .present)]⟩

def civil_a33 : Sec :=
  ⟨"kr/civil/2026-03-17/article/33", .present, [("p/1", .present)]⟩

def civil_a34 : Sec :=
  ⟨"kr/civil/2026-03-17/article/34", .present, [("p/1", .present)]⟩

def civil_a35 : Sec :=
  ⟨"kr/civil/2026-03-17/article/35", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a36 : Sec :=
  ⟨"kr/civil/2026-03-17/article/36", .present, [("p/1", .present)]⟩

def civil_a37 : Sec :=
  ⟨"kr/civil/2026-03-17/article/37", .present, [("p/1", .present)]⟩

def civil_a38 : Sec :=
  ⟨"kr/civil/2026-03-17/article/38", .present, [("p/1", .present)]⟩

def civil_a39 : Sec :=
  ⟨"kr/civil/2026-03-17/article/39", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a40 : Sec :=
  ⟨"kr/civil/2026-03-17/article/40", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present), ("p/1/i/5", .present), ("p/1/i/6", .present), ("p/1/i/7", .present)]⟩

def civil_a41 : Sec :=
  ⟨"kr/civil/2026-03-17/article/41", .present, [("p/1", .present)]⟩

def civil_a42 : Sec :=
  ⟨"kr/civil/2026-03-17/article/42", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a43 : Sec :=
  ⟨"kr/civil/2026-03-17/article/43", .present, [("p/1", .present)]⟩

def civil_a44 : Sec :=
  ⟨"kr/civil/2026-03-17/article/44", .present, [("p/1", .present)]⟩

def civil_a45 : Sec :=
  ⟨"kr/civil/2026-03-17/article/45", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a46 : Sec :=
  ⟨"kr/civil/2026-03-17/article/46", .present, [("p/1", .present)]⟩

def civil_a47 : Sec :=
  ⟨"kr/civil/2026-03-17/article/47", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a48 : Sec :=
  ⟨"kr/civil/2026-03-17/article/48", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a49 : Sec :=
  ⟨"kr/civil/2026-03-17/article/49", .present, [("p/1", .present), ("p/2", .present), ("p/2/i/1", .present), ("p/2/i/2", .present), ("p/2/i/3", .present), ("p/2/i/4", .present), ("p/2/i/5", .present), ("p/2/i/6", .present), ("p/2/i/7", .present), ("p/2/i/8", .present), ("p/2/i/9", .present)]⟩

def civil_a50 : Sec :=
  ⟨"kr/civil/2026-03-17/article/50", .present, [("p/1", .present)]⟩

def civil_a51 : Sec :=
  ⟨"kr/civil/2026-03-17/article/51", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a52 : Sec :=
  ⟨"kr/civil/2026-03-17/article/52", .present, [("p/1", .present)]⟩

def civil_a52_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/52_2", .present, [("p/1", .present)]⟩

def civil_a53 : Sec :=
  ⟨"kr/civil/2026-03-17/article/53", .present, [("p/1", .present)]⟩

def civil_a54 : Sec :=
  ⟨"kr/civil/2026-03-17/article/54", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a55 : Sec :=
  ⟨"kr/civil/2026-03-17/article/55", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a56 : Sec :=
  ⟨"kr/civil/2026-03-17/article/56", .present, [("p/1", .present)]⟩

def civil_a57 : Sec :=
  ⟨"kr/civil/2026-03-17/article/57", .present, [("p/1", .present)]⟩

def civil_a58 : Sec :=
  ⟨"kr/civil/2026-03-17/article/58", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a59 : Sec :=
  ⟨"kr/civil/2026-03-17/article/59", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a60 : Sec :=
  ⟨"kr/civil/2026-03-17/article/60", .present, [("p/1", .present)]⟩

def civil_a60_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/60_2", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a61 : Sec :=
  ⟨"kr/civil/2026-03-17/article/61", .present, [("p/1", .present)]⟩

def civil_a62 : Sec :=
  ⟨"kr/civil/2026-03-17/article/62", .present, [("p/1", .present)]⟩

def civil_a63 : Sec :=
  ⟨"kr/civil/2026-03-17/article/63", .present, [("p/1", .present)]⟩

def civil_a64 : Sec :=
  ⟨"kr/civil/2026-03-17/article/64", .present, [("p/1", .present)]⟩

def civil_a65 : Sec :=
  ⟨"kr/civil/2026-03-17/article/65", .present, [("p/1", .present)]⟩

def civil_a66 : Sec :=
  ⟨"kr/civil/2026-03-17/article/66", .present, [("p/1", .present)]⟩

def civil_a67 : Sec :=
  ⟨"kr/civil/2026-03-17/article/67", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present)]⟩

def civil_a68 : Sec :=
  ⟨"kr/civil/2026-03-17/article/68", .present, [("p/1", .present)]⟩

def civil_a69 : Sec :=
  ⟨"kr/civil/2026-03-17/article/69", .present, [("p/1", .present)]⟩

def civil_a70 : Sec :=
  ⟨"kr/civil/2026-03-17/article/70", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a71 : Sec :=
  ⟨"kr/civil/2026-03-17/article/71", .present, [("p/1", .present)]⟩

def civil_a72 : Sec :=
  ⟨"kr/civil/2026-03-17/article/72", .present, [("p/1", .present)]⟩

def civil_a73 : Sec :=
  ⟨"kr/civil/2026-03-17/article/73", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a74 : Sec :=
  ⟨"kr/civil/2026-03-17/article/74", .present, [("p/1", .present)]⟩

def civil_a75 : Sec :=
  ⟨"kr/civil/2026-03-17/article/75", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a76 : Sec :=
  ⟨"kr/civil/2026-03-17/article/76", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a77 : Sec :=
  ⟨"kr/civil/2026-03-17/article/77", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a78 : Sec :=
  ⟨"kr/civil/2026-03-17/article/78", .present, [("p/1", .present)]⟩

def civil_a79 : Sec :=
  ⟨"kr/civil/2026-03-17/article/79", .present, [("p/1", .present)]⟩

def civil_a80 : Sec :=
  ⟨"kr/civil/2026-03-17/article/80", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a81 : Sec :=
  ⟨"kr/civil/2026-03-17/article/81", .present, [("p/1", .present)]⟩

def civil_a82 : Sec :=
  ⟨"kr/civil/2026-03-17/article/82", .present, [("p/1", .present)]⟩

def civil_a83 : Sec :=
  ⟨"kr/civil/2026-03-17/article/83", .present, [("p/1", .present)]⟩

def civil_a84 : Sec :=
  ⟨"kr/civil/2026-03-17/article/84", .present, [("p/1", .present)]⟩

def civil_a85 : Sec :=
  ⟨"kr/civil/2026-03-17/article/85", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/2", .present)]⟩

def civil_a86 : Sec :=
  ⟨"kr/civil/2026-03-17/article/86", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a87 : Sec :=
  ⟨"kr/civil/2026-03-17/article/87", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/2", .present)]⟩

def civil_a88 : Sec :=
  ⟨"kr/civil/2026-03-17/article/88", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a89 : Sec :=
  ⟨"kr/civil/2026-03-17/article/89", .present, [("p/1", .present)]⟩

def civil_a90 : Sec :=
  ⟨"kr/civil/2026-03-17/article/90", .present, [("p/1", .present)]⟩

def civil_a91 : Sec :=
  ⟨"kr/civil/2026-03-17/article/91", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a92 : Sec :=
  ⟨"kr/civil/2026-03-17/article/92", .present, [("p/1", .present)]⟩

def civil_a93 : Sec :=
  ⟨"kr/civil/2026-03-17/article/93", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a94 : Sec :=
  ⟨"kr/civil/2026-03-17/article/94", .present, [("p/1", .present)]⟩

def civil_a95 : Sec :=
  ⟨"kr/civil/2026-03-17/article/95", .present, [("p/1", .present)]⟩

def civil_a96 : Sec :=
  ⟨"kr/civil/2026-03-17/article/96", .present, [("p/1", .present)]⟩

def civil_a97 : Sec :=
  ⟨"kr/civil/2026-03-17/article/97", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present), ("p/1/i/5", .present), ("p/1/i/6", .present), ("p/1/i/7", .present)]⟩

def civil_a98 : Sec :=
  ⟨"kr/civil/2026-03-17/article/98", .present, [("p/1", .present)]⟩

def civil_a99 : Sec :=
  ⟨"kr/civil/2026-03-17/article/99", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a100 : Sec :=
  ⟨"kr/civil/2026-03-17/article/100", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a101 : Sec :=
  ⟨"kr/civil/2026-03-17/article/101", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a102 : Sec :=
  ⟨"kr/civil/2026-03-17/article/102", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a103 : Sec :=
  ⟨"kr/civil/2026-03-17/article/103", .present, [("p/1", .present)]⟩

def civil_a104 : Sec :=
  ⟨"kr/civil/2026-03-17/article/104", .present, [("p/1", .present)]⟩

def civil_a105 : Sec :=
  ⟨"kr/civil/2026-03-17/article/105", .present, [("p/1", .present)]⟩

def civil_a106 : Sec :=
  ⟨"kr/civil/2026-03-17/article/106", .present, [("p/1", .present)]⟩

def civil_a107 : Sec :=
  ⟨"kr/civil/2026-03-17/article/107", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a108 : Sec :=
  ⟨"kr/civil/2026-03-17/article/108", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a109 : Sec :=
  ⟨"kr/civil/2026-03-17/article/109", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a110 : Sec :=
  ⟨"kr/civil/2026-03-17/article/110", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a111 : Sec :=
  ⟨"kr/civil/2026-03-17/article/111", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a112 : Sec :=
  ⟨"kr/civil/2026-03-17/article/112", .present, [("p/1", .present)]⟩

def civil_a113 : Sec :=
  ⟨"kr/civil/2026-03-17/article/113", .present, [("p/1", .present)]⟩

def civil_a114 : Sec :=
  ⟨"kr/civil/2026-03-17/article/114", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a115 : Sec :=
  ⟨"kr/civil/2026-03-17/article/115", .present, [("p/1", .present)]⟩

def civil_a116 : Sec :=
  ⟨"kr/civil/2026-03-17/article/116", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a117 : Sec :=
  ⟨"kr/civil/2026-03-17/article/117", .present, [("p/1", .present)]⟩

def civil_a118 : Sec :=
  ⟨"kr/civil/2026-03-17/article/118", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present)]⟩

def civil_a119 : Sec :=
  ⟨"kr/civil/2026-03-17/article/119", .present, [("p/1", .present)]⟩

def civil_a120 : Sec :=
  ⟨"kr/civil/2026-03-17/article/120", .present, [("p/1", .present)]⟩

def civil_a121 : Sec :=
  ⟨"kr/civil/2026-03-17/article/121", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a122 : Sec :=
  ⟨"kr/civil/2026-03-17/article/122", .present, [("p/1", .present)]⟩

def civil_a123 : Sec :=
  ⟨"kr/civil/2026-03-17/article/123", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a124 : Sec :=
  ⟨"kr/civil/2026-03-17/article/124", .present, [("p/1", .present)]⟩

def civil_a125 : Sec :=
  ⟨"kr/civil/2026-03-17/article/125", .present, [("p/1", .present)]⟩

def civil_a126 : Sec :=
  ⟨"kr/civil/2026-03-17/article/126", .present, [("p/1", .present)]⟩

def civil_a127 : Sec :=
  ⟨"kr/civil/2026-03-17/article/127", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present)]⟩

def civil_a128 : Sec :=
  ⟨"kr/civil/2026-03-17/article/128", .present, [("p/1", .present)]⟩

def civil_a129 : Sec :=
  ⟨"kr/civil/2026-03-17/article/129", .present, [("p/1", .present)]⟩

def civil_a130 : Sec :=
  ⟨"kr/civil/2026-03-17/article/130", .present, [("p/1", .present)]⟩

def civil_a131 : Sec :=
  ⟨"kr/civil/2026-03-17/article/131", .present, [("p/1", .present)]⟩

def civil_a132 : Sec :=
  ⟨"kr/civil/2026-03-17/article/132", .present, [("p/1", .present)]⟩

def civil_a133 : Sec :=
  ⟨"kr/civil/2026-03-17/article/133", .present, [("p/1", .present)]⟩

def civil_a134 : Sec :=
  ⟨"kr/civil/2026-03-17/article/134", .present, [("p/1", .present)]⟩

def civil_a135 : Sec :=
  ⟨"kr/civil/2026-03-17/article/135", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a136 : Sec :=
  ⟨"kr/civil/2026-03-17/article/136", .present, [("p/1", .present)]⟩

def civil_a137 : Sec :=
  ⟨"kr/civil/2026-03-17/article/137", .present, [("p/1", .present)]⟩

def civil_a138 : Sec :=
  ⟨"kr/civil/2026-03-17/article/138", .present, [("p/1", .present)]⟩

def civil_a139 : Sec :=
  ⟨"kr/civil/2026-03-17/article/139", .present, [("p/1", .present)]⟩

def civil_a140 : Sec :=
  ⟨"kr/civil/2026-03-17/article/140", .present, [("p/1", .present)]⟩

def civil_a141 : Sec :=
  ⟨"kr/civil/2026-03-17/article/141", .present, [("p/1", .present)]⟩

def civil_a142 : Sec :=
  ⟨"kr/civil/2026-03-17/article/142", .present, [("p/1", .present)]⟩

def civil_a143 : Sec :=
  ⟨"kr/civil/2026-03-17/article/143", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a144 : Sec :=
  ⟨"kr/civil/2026-03-17/article/144", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a145 : Sec :=
  ⟨"kr/civil/2026-03-17/article/145", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present), ("p/1/i/5", .present), ("p/1/i/6", .present)]⟩

def civil_a146 : Sec :=
  ⟨"kr/civil/2026-03-17/article/146", .present, [("p/1", .present)]⟩

def civil_a147 : Sec :=
  ⟨"kr/civil/2026-03-17/article/147", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a148 : Sec :=
  ⟨"kr/civil/2026-03-17/article/148", .present, [("p/1", .present)]⟩

def civil_a149 : Sec :=
  ⟨"kr/civil/2026-03-17/article/149", .present, [("p/1", .present)]⟩

def civil_a150 : Sec :=
  ⟨"kr/civil/2026-03-17/article/150", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a151 : Sec :=
  ⟨"kr/civil/2026-03-17/article/151", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a152 : Sec :=
  ⟨"kr/civil/2026-03-17/article/152", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a153 : Sec :=
  ⟨"kr/civil/2026-03-17/article/153", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a154 : Sec :=
  ⟨"kr/civil/2026-03-17/article/154", .present, [("p/1", .present)]⟩

def civil_a155 : Sec :=
  ⟨"kr/civil/2026-03-17/article/155", .present, [("p/1", .present)]⟩

def civil_a156 : Sec :=
  ⟨"kr/civil/2026-03-17/article/156", .present, [("p/1", .present)]⟩

def civil_a157 : Sec :=
  ⟨"kr/civil/2026-03-17/article/157", .present, [("p/1", .present)]⟩

def civil_a158 : Sec :=
  ⟨"kr/civil/2026-03-17/article/158", .present, [("p/1", .present)]⟩

def civil_a159 : Sec :=
  ⟨"kr/civil/2026-03-17/article/159", .present, [("p/1", .present)]⟩

def civil_a160 : Sec :=
  ⟨"kr/civil/2026-03-17/article/160", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a161 : Sec :=
  ⟨"kr/civil/2026-03-17/article/161", .present, [("p/1", .present)]⟩

def civil_a162 : Sec :=
  ⟨"kr/civil/2026-03-17/article/162", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a163 : Sec :=
  ⟨"kr/civil/2026-03-17/article/163", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present), ("p/1/i/5", .present), ("p/1/i/6", .present), ("p/1/i/7", .present)]⟩

def civil_a164 : Sec :=
  ⟨"kr/civil/2026-03-17/article/164", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present)]⟩

def civil_a165 : Sec :=
  ⟨"kr/civil/2026-03-17/article/165", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a166 : Sec :=
  ⟨"kr/civil/2026-03-17/article/166", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a167 : Sec :=
  ⟨"kr/civil/2026-03-17/article/167", .present, [("p/1", .present)]⟩

def civil_a168 : Sec :=
  ⟨"kr/civil/2026-03-17/article/168", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present)]⟩

def civil_a169 : Sec :=
  ⟨"kr/civil/2026-03-17/article/169", .present, [("p/1", .present)]⟩

def civil_a170 : Sec :=
  ⟨"kr/civil/2026-03-17/article/170", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a171 : Sec :=
  ⟨"kr/civil/2026-03-17/article/171", .present, [("p/1", .present)]⟩

def civil_a172 : Sec :=
  ⟨"kr/civil/2026-03-17/article/172", .present, [("p/1", .present)]⟩

def civil_a173 : Sec :=
  ⟨"kr/civil/2026-03-17/article/173", .present, [("p/1", .present)]⟩

def civil_a174 : Sec :=
  ⟨"kr/civil/2026-03-17/article/174", .present, [("p/1", .present)]⟩

def civil_a175 : Sec :=
  ⟨"kr/civil/2026-03-17/article/175", .present, [("p/1", .present)]⟩

def civil_a176 : Sec :=
  ⟨"kr/civil/2026-03-17/article/176", .present, [("p/1", .present)]⟩

def civil_a177 : Sec :=
  ⟨"kr/civil/2026-03-17/article/177", .present, [("p/1", .present)]⟩

def civil_a178 : Sec :=
  ⟨"kr/civil/2026-03-17/article/178", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a179 : Sec :=
  ⟨"kr/civil/2026-03-17/article/179", .present, [("p/1", .present)]⟩

def civil_a180 : Sec :=
  ⟨"kr/civil/2026-03-17/article/180", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a181 : Sec :=
  ⟨"kr/civil/2026-03-17/article/181", .present, [("p/1", .present)]⟩

def civil_a182 : Sec :=
  ⟨"kr/civil/2026-03-17/article/182", .present, [("p/1", .present)]⟩

def civil_a183 : Sec :=
  ⟨"kr/civil/2026-03-17/article/183", .present, [("p/1", .present)]⟩

def civil_a184 : Sec :=
  ⟨"kr/civil/2026-03-17/article/184", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a185 : Sec :=
  ⟨"kr/civil/2026-03-17/article/185", .present, [("p/1", .present)]⟩

def civil_a186 : Sec :=
  ⟨"kr/civil/2026-03-17/article/186", .present, [("p/1", .present)]⟩

def civil_a187 : Sec :=
  ⟨"kr/civil/2026-03-17/article/187", .present, [("p/1", .present)]⟩

def civil_a188 : Sec :=
  ⟨"kr/civil/2026-03-17/article/188", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a189 : Sec :=
  ⟨"kr/civil/2026-03-17/article/189", .present, [("p/1", .present)]⟩

def civil_a190 : Sec :=
  ⟨"kr/civil/2026-03-17/article/190", .present, [("p/1", .present)]⟩

def civil_a191 : Sec :=
  ⟨"kr/civil/2026-03-17/article/191", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a192 : Sec :=
  ⟨"kr/civil/2026-03-17/article/192", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a193 : Sec :=
  ⟨"kr/civil/2026-03-17/article/193", .present, [("p/1", .present)]⟩

def civil_a194 : Sec :=
  ⟨"kr/civil/2026-03-17/article/194", .present, [("p/1", .present)]⟩

def civil_a195 : Sec :=
  ⟨"kr/civil/2026-03-17/article/195", .present, [("p/1", .present)]⟩

def civil_a196 : Sec :=
  ⟨"kr/civil/2026-03-17/article/196", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a197 : Sec :=
  ⟨"kr/civil/2026-03-17/article/197", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a198 : Sec :=
  ⟨"kr/civil/2026-03-17/article/198", .present, [("p/1", .present)]⟩

def civil_a199 : Sec :=
  ⟨"kr/civil/2026-03-17/article/199", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a200 : Sec :=
  ⟨"kr/civil/2026-03-17/article/200", .present, [("p/1", .present)]⟩

def civil_a201 : Sec :=
  ⟨"kr/civil/2026-03-17/article/201", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a202 : Sec :=
  ⟨"kr/civil/2026-03-17/article/202", .present, [("p/1", .present)]⟩

def civil_a203 : Sec :=
  ⟨"kr/civil/2026-03-17/article/203", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a204 : Sec :=
  ⟨"kr/civil/2026-03-17/article/204", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a205 : Sec :=
  ⟨"kr/civil/2026-03-17/article/205", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a206 : Sec :=
  ⟨"kr/civil/2026-03-17/article/206", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a207 : Sec :=
  ⟨"kr/civil/2026-03-17/article/207", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a208 : Sec :=
  ⟨"kr/civil/2026-03-17/article/208", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a209 : Sec :=
  ⟨"kr/civil/2026-03-17/article/209", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a210 : Sec :=
  ⟨"kr/civil/2026-03-17/article/210", .present, [("p/1", .present)]⟩

def civil_a211 : Sec :=
  ⟨"kr/civil/2026-03-17/article/211", .present, [("p/1", .present)]⟩

def civil_a212 : Sec :=
  ⟨"kr/civil/2026-03-17/article/212", .present, [("p/1", .present)]⟩

def civil_a213 : Sec :=
  ⟨"kr/civil/2026-03-17/article/213", .present, [("p/1", .present)]⟩

def civil_a214 : Sec :=
  ⟨"kr/civil/2026-03-17/article/214", .present, [("p/1", .present)]⟩

def civil_a215 : Sec :=
  ⟨"kr/civil/2026-03-17/article/215", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a216 : Sec :=
  ⟨"kr/civil/2026-03-17/article/216", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a217 : Sec :=
  ⟨"kr/civil/2026-03-17/article/217", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a218 : Sec :=
  ⟨"kr/civil/2026-03-17/article/218", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a219 : Sec :=
  ⟨"kr/civil/2026-03-17/article/219", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a220 : Sec :=
  ⟨"kr/civil/2026-03-17/article/220", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a221 : Sec :=
  ⟨"kr/civil/2026-03-17/article/221", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a222 : Sec :=
  ⟨"kr/civil/2026-03-17/article/222", .present, [("p/1", .present)]⟩

def civil_a223 : Sec :=
  ⟨"kr/civil/2026-03-17/article/223", .present, [("p/1", .present)]⟩

def civil_a224 : Sec :=
  ⟨"kr/civil/2026-03-17/article/224", .present, [("p/1", .present)]⟩

def civil_a225 : Sec :=
  ⟨"kr/civil/2026-03-17/article/225", .present, [("p/1", .present)]⟩

def civil_a226 : Sec :=
  ⟨"kr/civil/2026-03-17/article/226", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a227 : Sec :=
  ⟨"kr/civil/2026-03-17/article/227", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a228 : Sec :=
  ⟨"kr/civil/2026-03-17/article/228", .present, [("p/1", .present)]⟩

def civil_a229 : Sec :=
  ⟨"kr/civil/2026-03-17/article/229", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a230 : Sec :=
  ⟨"kr/civil/2026-03-17/article/230", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a231 : Sec :=
  ⟨"kr/civil/2026-03-17/article/231", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a232 : Sec :=
  ⟨"kr/civil/2026-03-17/article/232", .present, [("p/1", .present)]⟩

def civil_a233 : Sec :=
  ⟨"kr/civil/2026-03-17/article/233", .present, [("p/1", .present)]⟩

def civil_a234 : Sec :=
  ⟨"kr/civil/2026-03-17/article/234", .present, [("p/1", .present)]⟩

def civil_a235 : Sec :=
  ⟨"kr/civil/2026-03-17/article/235", .present, [("p/1", .present)]⟩

def civil_a236 : Sec :=
  ⟨"kr/civil/2026-03-17/article/236", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a237 : Sec :=
  ⟨"kr/civil/2026-03-17/article/237", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a238 : Sec :=
  ⟨"kr/civil/2026-03-17/article/238", .present, [("p/1", .present)]⟩

def civil_a239 : Sec :=
  ⟨"kr/civil/2026-03-17/article/239", .present, [("p/1", .present)]⟩

def civil_a240 : Sec :=
  ⟨"kr/civil/2026-03-17/article/240", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a241 : Sec :=
  ⟨"kr/civil/2026-03-17/article/241", .present, [("p/1", .present)]⟩

def civil_a242 : Sec :=
  ⟨"kr/civil/2026-03-17/article/242", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a243 : Sec :=
  ⟨"kr/civil/2026-03-17/article/243", .present, [("p/1", .present)]⟩

def civil_a244 : Sec :=
  ⟨"kr/civil/2026-03-17/article/244", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a245 : Sec :=
  ⟨"kr/civil/2026-03-17/article/245", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a246 : Sec :=
  ⟨"kr/civil/2026-03-17/article/246", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a247 : Sec :=
  ⟨"kr/civil/2026-03-17/article/247", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a248 : Sec :=
  ⟨"kr/civil/2026-03-17/article/248", .present, [("p/1", .present)]⟩

def civil_a249 : Sec :=
  ⟨"kr/civil/2026-03-17/article/249", .present, [("p/1", .present)]⟩

def civil_a250 : Sec :=
  ⟨"kr/civil/2026-03-17/article/250", .present, [("p/1", .present)]⟩

def civil_a251 : Sec :=
  ⟨"kr/civil/2026-03-17/article/251", .present, [("p/1", .present)]⟩

def civil_a252 : Sec :=
  ⟨"kr/civil/2026-03-17/article/252", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a253 : Sec :=
  ⟨"kr/civil/2026-03-17/article/253", .present, [("p/1", .present)]⟩

def civil_a254 : Sec :=
  ⟨"kr/civil/2026-03-17/article/254", .present, [("p/1", .present)]⟩

def civil_a255 : Sec :=
  ⟨"kr/civil/2026-03-17/article/255", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a256 : Sec :=
  ⟨"kr/civil/2026-03-17/article/256", .present, [("p/1", .present)]⟩

def civil_a257 : Sec :=
  ⟨"kr/civil/2026-03-17/article/257", .present, [("p/1", .present)]⟩

def civil_a258 : Sec :=
  ⟨"kr/civil/2026-03-17/article/258", .present, [("p/1", .present)]⟩

def civil_a259 : Sec :=
  ⟨"kr/civil/2026-03-17/article/259", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a260 : Sec :=
  ⟨"kr/civil/2026-03-17/article/260", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a261 : Sec :=
  ⟨"kr/civil/2026-03-17/article/261", .present, [("p/1", .present)]⟩

def civil_a262 : Sec :=
  ⟨"kr/civil/2026-03-17/article/262", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a263 : Sec :=
  ⟨"kr/civil/2026-03-17/article/263", .present, [("p/1", .present)]⟩

def civil_a264 : Sec :=
  ⟨"kr/civil/2026-03-17/article/264", .present, [("p/1", .present)]⟩

def civil_a265 : Sec :=
  ⟨"kr/civil/2026-03-17/article/265", .present, [("p/1", .present)]⟩

def civil_a266 : Sec :=
  ⟨"kr/civil/2026-03-17/article/266", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a267 : Sec :=
  ⟨"kr/civil/2026-03-17/article/267", .present, [("p/1", .present)]⟩

def civil_a268 : Sec :=
  ⟨"kr/civil/2026-03-17/article/268", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a269 : Sec :=
  ⟨"kr/civil/2026-03-17/article/269", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a270 : Sec :=
  ⟨"kr/civil/2026-03-17/article/270", .present, [("p/1", .present)]⟩

def civil_a271 : Sec :=
  ⟨"kr/civil/2026-03-17/article/271", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a272 : Sec :=
  ⟨"kr/civil/2026-03-17/article/272", .present, [("p/1", .present)]⟩

def civil_a273 : Sec :=
  ⟨"kr/civil/2026-03-17/article/273", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a274 : Sec :=
  ⟨"kr/civil/2026-03-17/article/274", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a275 : Sec :=
  ⟨"kr/civil/2026-03-17/article/275", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a276 : Sec :=
  ⟨"kr/civil/2026-03-17/article/276", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a277 : Sec :=
  ⟨"kr/civil/2026-03-17/article/277", .present, [("p/1", .present)]⟩

def civil_a278 : Sec :=
  ⟨"kr/civil/2026-03-17/article/278", .present, [("p/1", .present)]⟩

def civil_a279 : Sec :=
  ⟨"kr/civil/2026-03-17/article/279", .present, [("p/1", .present)]⟩

def civil_a280 : Sec :=
  ⟨"kr/civil/2026-03-17/article/280", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/2", .present)]⟩

def civil_a281 : Sec :=
  ⟨"kr/civil/2026-03-17/article/281", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a282 : Sec :=
  ⟨"kr/civil/2026-03-17/article/282", .present, [("p/1", .present)]⟩

def civil_a283 : Sec :=
  ⟨"kr/civil/2026-03-17/article/283", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a284 : Sec :=
  ⟨"kr/civil/2026-03-17/article/284", .present, [("p/1", .present)]⟩

def civil_a285 : Sec :=
  ⟨"kr/civil/2026-03-17/article/285", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a286 : Sec :=
  ⟨"kr/civil/2026-03-17/article/286", .present, [("p/1", .present)]⟩

def civil_a287 : Sec :=
  ⟨"kr/civil/2026-03-17/article/287", .present, [("p/1", .present)]⟩

def civil_a288 : Sec :=
  ⟨"kr/civil/2026-03-17/article/288", .present, [("p/1", .present)]⟩

def civil_a289 : Sec :=
  ⟨"kr/civil/2026-03-17/article/289", .present, [("p/1", .present)]⟩

def civil_a289_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/289_2", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a290 : Sec :=
  ⟨"kr/civil/2026-03-17/article/290", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a291 : Sec :=
  ⟨"kr/civil/2026-03-17/article/291", .present, [("p/1", .present)]⟩

def civil_a292 : Sec :=
  ⟨"kr/civil/2026-03-17/article/292", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a293 : Sec :=
  ⟨"kr/civil/2026-03-17/article/293", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a294 : Sec :=
  ⟨"kr/civil/2026-03-17/article/294", .present, [("p/1", .present)]⟩

def civil_a295 : Sec :=
  ⟨"kr/civil/2026-03-17/article/295", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a296 : Sec :=
  ⟨"kr/civil/2026-03-17/article/296", .present, [("p/1", .present)]⟩

def civil_a297 : Sec :=
  ⟨"kr/civil/2026-03-17/article/297", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a298 : Sec :=
  ⟨"kr/civil/2026-03-17/article/298", .present, [("p/1", .present)]⟩

def civil_a299 : Sec :=
  ⟨"kr/civil/2026-03-17/article/299", .present, [("p/1", .present)]⟩

def civil_a300 : Sec :=
  ⟨"kr/civil/2026-03-17/article/300", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a301 : Sec :=
  ⟨"kr/civil/2026-03-17/article/301", .present, [("p/1", .present)]⟩

def civil_a302 : Sec :=
  ⟨"kr/civil/2026-03-17/article/302", .present, [("p/1", .present)]⟩

def civil_a303 : Sec :=
  ⟨"kr/civil/2026-03-17/article/303", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a304 : Sec :=
  ⟨"kr/civil/2026-03-17/article/304", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a305 : Sec :=
  ⟨"kr/civil/2026-03-17/article/305", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a306 : Sec :=
  ⟨"kr/civil/2026-03-17/article/306", .present, [("p/1", .present)]⟩

def civil_a307 : Sec :=
  ⟨"kr/civil/2026-03-17/article/307", .present, [("p/1", .present)]⟩

def civil_a308 : Sec :=
  ⟨"kr/civil/2026-03-17/article/308", .present, [("p/1", .present)]⟩

def civil_a309 : Sec :=
  ⟨"kr/civil/2026-03-17/article/309", .present, [("p/1", .present)]⟩

def civil_a310 : Sec :=
  ⟨"kr/civil/2026-03-17/article/310", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a311 : Sec :=
  ⟨"kr/civil/2026-03-17/article/311", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a312 : Sec :=
  ⟨"kr/civil/2026-03-17/article/312", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def civil_a312_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/312_2", .present, [("p/1", .present)]⟩

def civil_a313 : Sec :=
  ⟨"kr/civil/2026-03-17/article/313", .present, [("p/1", .present)]⟩

def civil_a314 : Sec :=
  ⟨"kr/civil/2026-03-17/article/314", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a315 : Sec :=
  ⟨"kr/civil/2026-03-17/article/315", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a316 : Sec :=
  ⟨"kr/civil/2026-03-17/article/316", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a317 : Sec :=
  ⟨"kr/civil/2026-03-17/article/317", .present, [("p/1", .present)]⟩

def civil_a318 : Sec :=
  ⟨"kr/civil/2026-03-17/article/318", .present, [("p/1", .present)]⟩

def civil_a319 : Sec :=
  ⟨"kr/civil/2026-03-17/article/319", .present, [("p/1", .present)]⟩

def civil_a320 : Sec :=
  ⟨"kr/civil/2026-03-17/article/320", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a321 : Sec :=
  ⟨"kr/civil/2026-03-17/article/321", .present, [("p/1", .present)]⟩

def civil_a322 : Sec :=
  ⟨"kr/civil/2026-03-17/article/322", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a323 : Sec :=
  ⟨"kr/civil/2026-03-17/article/323", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a324 : Sec :=
  ⟨"kr/civil/2026-03-17/article/324", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a325 : Sec :=
  ⟨"kr/civil/2026-03-17/article/325", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a326 : Sec :=
  ⟨"kr/civil/2026-03-17/article/326", .present, [("p/1", .present)]⟩

def civil_a327 : Sec :=
  ⟨"kr/civil/2026-03-17/article/327", .present, [("p/1", .present)]⟩

def civil_a328 : Sec :=
  ⟨"kr/civil/2026-03-17/article/328", .present, [("p/1", .present)]⟩

def civil_a329 : Sec :=
  ⟨"kr/civil/2026-03-17/article/329", .present, [("p/1", .present)]⟩

def civil_a330 : Sec :=
  ⟨"kr/civil/2026-03-17/article/330", .present, [("p/1", .present)]⟩

def civil_a331 : Sec :=
  ⟨"kr/civil/2026-03-17/article/331", .present, [("p/1", .present)]⟩

def civil_a332 : Sec :=
  ⟨"kr/civil/2026-03-17/article/332", .present, [("p/1", .present)]⟩

def civil_a333 : Sec :=
  ⟨"kr/civil/2026-03-17/article/333", .present, [("p/1", .present)]⟩

def civil_a334 : Sec :=
  ⟨"kr/civil/2026-03-17/article/334", .present, [("p/1", .present)]⟩

def civil_a335 : Sec :=
  ⟨"kr/civil/2026-03-17/article/335", .present, [("p/1", .present)]⟩

def civil_a336 : Sec :=
  ⟨"kr/civil/2026-03-17/article/336", .present, [("p/1", .present)]⟩

def civil_a337 : Sec :=
  ⟨"kr/civil/2026-03-17/article/337", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a338 : Sec :=
  ⟨"kr/civil/2026-03-17/article/338", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a339 : Sec :=
  ⟨"kr/civil/2026-03-17/article/339", .present, [("p/1", .present)]⟩

def civil_a340 : Sec :=
  ⟨"kr/civil/2026-03-17/article/340", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a341 : Sec :=
  ⟨"kr/civil/2026-03-17/article/341", .present, [("p/1", .present)]⟩

def civil_a342 : Sec :=
  ⟨"kr/civil/2026-03-17/article/342", .present, [("p/1", .present)]⟩

def civil_a343 : Sec :=
  ⟨"kr/civil/2026-03-17/article/343", .present, [("p/1", .present)]⟩

def civil_a344 : Sec :=
  ⟨"kr/civil/2026-03-17/article/344", .present, [("p/1", .present)]⟩

def civil_a345 : Sec :=
  ⟨"kr/civil/2026-03-17/article/345", .present, [("p/1", .present)]⟩

def civil_a346 : Sec :=
  ⟨"kr/civil/2026-03-17/article/346", .present, [("p/1", .present)]⟩

def civil_a347 : Sec :=
  ⟨"kr/civil/2026-03-17/article/347", .present, [("p/1", .present)]⟩

def civil_a348 : Sec :=
  ⟨"kr/civil/2026-03-17/article/348", .present, [("p/1", .present)]⟩

def civil_a349 : Sec :=
  ⟨"kr/civil/2026-03-17/article/349", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a350 : Sec :=
  ⟨"kr/civil/2026-03-17/article/350", .present, [("p/1", .present)]⟩

def civil_a351 : Sec :=
  ⟨"kr/civil/2026-03-17/article/351", .present, [("p/1", .present)]⟩

def civil_a352 : Sec :=
  ⟨"kr/civil/2026-03-17/article/352", .present, [("p/1", .present)]⟩

def civil_a353 : Sec :=
  ⟨"kr/civil/2026-03-17/article/353", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def civil_a354 : Sec :=
  ⟨"kr/civil/2026-03-17/article/354", .present, [("p/1", .present)]⟩

def civil_a355 : Sec :=
  ⟨"kr/civil/2026-03-17/article/355", .present, [("p/1", .present)]⟩

def civil_a356 : Sec :=
  ⟨"kr/civil/2026-03-17/article/356", .present, [("p/1", .present)]⟩

def civil_a357 : Sec :=
  ⟨"kr/civil/2026-03-17/article/357", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a358 : Sec :=
  ⟨"kr/civil/2026-03-17/article/358", .present, [("p/1", .present)]⟩

def civil_a359 : Sec :=
  ⟨"kr/civil/2026-03-17/article/359", .present, [("p/1", .present)]⟩

def civil_a360 : Sec :=
  ⟨"kr/civil/2026-03-17/article/360", .present, [("p/1", .present)]⟩

def civil_a361 : Sec :=
  ⟨"kr/civil/2026-03-17/article/361", .present, [("p/1", .present)]⟩

def civil_a362 : Sec :=
  ⟨"kr/civil/2026-03-17/article/362", .present, [("p/1", .present)]⟩

def civil_a363 : Sec :=
  ⟨"kr/civil/2026-03-17/article/363", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a364 : Sec :=
  ⟨"kr/civil/2026-03-17/article/364", .present, [("p/1", .present)]⟩

def civil_a365 : Sec :=
  ⟨"kr/civil/2026-03-17/article/365", .present, [("p/1", .present)]⟩

def civil_a366 : Sec :=
  ⟨"kr/civil/2026-03-17/article/366", .present, [("p/1", .present)]⟩

def civil_a367 : Sec :=
  ⟨"kr/civil/2026-03-17/article/367", .present, [("p/1", .present)]⟩

def civil_a368 : Sec :=
  ⟨"kr/civil/2026-03-17/article/368", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a369 : Sec :=
  ⟨"kr/civil/2026-03-17/article/369", .present, [("p/1", .present)]⟩

def civil_a370 : Sec :=
  ⟨"kr/civil/2026-03-17/article/370", .present, [("p/1", .present)]⟩

def civil_a371 : Sec :=
  ⟨"kr/civil/2026-03-17/article/371", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a372 : Sec :=
  ⟨"kr/civil/2026-03-17/article/372", .present, [("p/1", .present)]⟩

def civil_a373 : Sec :=
  ⟨"kr/civil/2026-03-17/article/373", .present, [("p/1", .present)]⟩

def civil_a374 : Sec :=
  ⟨"kr/civil/2026-03-17/article/374", .present, [("p/1", .present)]⟩

def civil_a375 : Sec :=
  ⟨"kr/civil/2026-03-17/article/375", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a376 : Sec :=
  ⟨"kr/civil/2026-03-17/article/376", .present, [("p/1", .present)]⟩

def civil_a377 : Sec :=
  ⟨"kr/civil/2026-03-17/article/377", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a378 : Sec :=
  ⟨"kr/civil/2026-03-17/article/378", .present, [("p/1", .present)]⟩

def civil_a379 : Sec :=
  ⟨"kr/civil/2026-03-17/article/379", .present, [("p/1", .present)]⟩

def civil_a380 : Sec :=
  ⟨"kr/civil/2026-03-17/article/380", .present, [("p/1", .present)]⟩

def civil_a381 : Sec :=
  ⟨"kr/civil/2026-03-17/article/381", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a382 : Sec :=
  ⟨"kr/civil/2026-03-17/article/382", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a383 : Sec :=
  ⟨"kr/civil/2026-03-17/article/383", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a384 : Sec :=
  ⟨"kr/civil/2026-03-17/article/384", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a385 : Sec :=
  ⟨"kr/civil/2026-03-17/article/385", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a386 : Sec :=
  ⟨"kr/civil/2026-03-17/article/386", .present, [("p/1", .present)]⟩

def civil_a387 : Sec :=
  ⟨"kr/civil/2026-03-17/article/387", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a388 : Sec :=
  ⟨"kr/civil/2026-03-17/article/388", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present)]⟩

def civil_a389 : Sec :=
  ⟨"kr/civil/2026-03-17/article/389", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def civil_a390 : Sec :=
  ⟨"kr/civil/2026-03-17/article/390", .present, [("p/1", .present)]⟩

def civil_a391 : Sec :=
  ⟨"kr/civil/2026-03-17/article/391", .present, [("p/1", .present)]⟩

def civil_a392 : Sec :=
  ⟨"kr/civil/2026-03-17/article/392", .present, [("p/1", .present)]⟩

def civil_a393 : Sec :=
  ⟨"kr/civil/2026-03-17/article/393", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a394 : Sec :=
  ⟨"kr/civil/2026-03-17/article/394", .present, [("p/1", .present)]⟩

def civil_a395 : Sec :=
  ⟨"kr/civil/2026-03-17/article/395", .present, [("p/1", .present)]⟩

def civil_a396 : Sec :=
  ⟨"kr/civil/2026-03-17/article/396", .present, [("p/1", .present)]⟩

def civil_a397 : Sec :=
  ⟨"kr/civil/2026-03-17/article/397", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a398 : Sec :=
  ⟨"kr/civil/2026-03-17/article/398", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present)]⟩

def civil_a399 : Sec :=
  ⟨"kr/civil/2026-03-17/article/399", .present, [("p/1", .present)]⟩

def civil_a400 : Sec :=
  ⟨"kr/civil/2026-03-17/article/400", .present, [("p/1", .present)]⟩

def civil_a401 : Sec :=
  ⟨"kr/civil/2026-03-17/article/401", .present, [("p/1", .present)]⟩

def civil_a402 : Sec :=
  ⟨"kr/civil/2026-03-17/article/402", .present, [("p/1", .present)]⟩

def civil_a403 : Sec :=
  ⟨"kr/civil/2026-03-17/article/403", .present, [("p/1", .present)]⟩

def civil_a404 : Sec :=
  ⟨"kr/civil/2026-03-17/article/404", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a405 : Sec :=
  ⟨"kr/civil/2026-03-17/article/405", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a406 : Sec :=
  ⟨"kr/civil/2026-03-17/article/406", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a407 : Sec :=
  ⟨"kr/civil/2026-03-17/article/407", .present, [("p/1", .present)]⟩

def civil_a408 : Sec :=
  ⟨"kr/civil/2026-03-17/article/408", .present, [("p/1", .present)]⟩

def civil_a409 : Sec :=
  ⟨"kr/civil/2026-03-17/article/409", .present, [("p/1", .present)]⟩

def civil_a410 : Sec :=
  ⟨"kr/civil/2026-03-17/article/410", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a411 : Sec :=
  ⟨"kr/civil/2026-03-17/article/411", .present, [("p/1", .present)]⟩

def civil_a412 : Sec :=
  ⟨"kr/civil/2026-03-17/article/412", .present, [("p/1", .present)]⟩

def civil_a413 : Sec :=
  ⟨"kr/civil/2026-03-17/article/413", .present, [("p/1", .present)]⟩

def civil_a414 : Sec :=
  ⟨"kr/civil/2026-03-17/article/414", .present, [("p/1", .present)]⟩

def civil_a415 : Sec :=
  ⟨"kr/civil/2026-03-17/article/415", .present, [("p/1", .present)]⟩

def civil_a416 : Sec :=
  ⟨"kr/civil/2026-03-17/article/416", .present, [("p/1", .present)]⟩

def civil_a417 : Sec :=
  ⟨"kr/civil/2026-03-17/article/417", .present, [("p/1", .present)]⟩

def civil_a418 : Sec :=
  ⟨"kr/civil/2026-03-17/article/418", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a419 : Sec :=
  ⟨"kr/civil/2026-03-17/article/419", .present, [("p/1", .present)]⟩

def civil_a420 : Sec :=
  ⟨"kr/civil/2026-03-17/article/420", .present, [("p/1", .present)]⟩

def civil_a421 : Sec :=
  ⟨"kr/civil/2026-03-17/article/421", .present, [("p/1", .present)]⟩

def civil_a422 : Sec :=
  ⟨"kr/civil/2026-03-17/article/422", .present, [("p/1", .present)]⟩

def civil_a423 : Sec :=
  ⟨"kr/civil/2026-03-17/article/423", .present, [("p/1", .present)]⟩

def civil_a424 : Sec :=
  ⟨"kr/civil/2026-03-17/article/424", .present, [("p/1", .present)]⟩

def civil_a425 : Sec :=
  ⟨"kr/civil/2026-03-17/article/425", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a426 : Sec :=
  ⟨"kr/civil/2026-03-17/article/426", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a427 : Sec :=
  ⟨"kr/civil/2026-03-17/article/427", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a428 : Sec :=
  ⟨"kr/civil/2026-03-17/article/428", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a428_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/428_2", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a428_3 : Sec :=
  ⟨"kr/civil/2026-03-17/article/428_3", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a429 : Sec :=
  ⟨"kr/civil/2026-03-17/article/429", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a430 : Sec :=
  ⟨"kr/civil/2026-03-17/article/430", .present, [("p/1", .present)]⟩

def civil_a431 : Sec :=
  ⟨"kr/civil/2026-03-17/article/431", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a432 : Sec :=
  ⟨"kr/civil/2026-03-17/article/432", .present, [("p/1", .present)]⟩

def civil_a433 : Sec :=
  ⟨"kr/civil/2026-03-17/article/433", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a434 : Sec :=
  ⟨"kr/civil/2026-03-17/article/434", .present, [("p/1", .present)]⟩

def civil_a435 : Sec :=
  ⟨"kr/civil/2026-03-17/article/435", .present, [("p/1", .present)]⟩

def civil_a436 : Sec :=
  ⟨"kr/civil/2026-03-17/article/436", .deleted, [("p/1", .deleted)]⟩

def civil_a436_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/436_2", .present, [("p/1", .present), ("p/2", .present), ("p/2/i/1", .present), ("p/2/i/2", .present), ("p/2/i/3", .present), ("p/3", .present), ("p/4", .present)]⟩

def civil_a437 : Sec :=
  ⟨"kr/civil/2026-03-17/article/437", .present, [("p/1", .present)]⟩

def civil_a438 : Sec :=
  ⟨"kr/civil/2026-03-17/article/438", .present, [("p/1", .present)]⟩

def civil_a439 : Sec :=
  ⟨"kr/civil/2026-03-17/article/439", .present, [("p/1", .present)]⟩

def civil_a440 : Sec :=
  ⟨"kr/civil/2026-03-17/article/440", .present, [("p/1", .present)]⟩

def civil_a441 : Sec :=
  ⟨"kr/civil/2026-03-17/article/441", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a442 : Sec :=
  ⟨"kr/civil/2026-03-17/article/442", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present), ("p/2", .present)]⟩

def civil_a443 : Sec :=
  ⟨"kr/civil/2026-03-17/article/443", .present, [("p/1", .present)]⟩

def civil_a444 : Sec :=
  ⟨"kr/civil/2026-03-17/article/444", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a445 : Sec :=
  ⟨"kr/civil/2026-03-17/article/445", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a446 : Sec :=
  ⟨"kr/civil/2026-03-17/article/446", .present, [("p/1", .present)]⟩

def civil_a447 : Sec :=
  ⟨"kr/civil/2026-03-17/article/447", .present, [("p/1", .present)]⟩

def civil_a448 : Sec :=
  ⟨"kr/civil/2026-03-17/article/448", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a449 : Sec :=
  ⟨"kr/civil/2026-03-17/article/449", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a450 : Sec :=
  ⟨"kr/civil/2026-03-17/article/450", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a451 : Sec :=
  ⟨"kr/civil/2026-03-17/article/451", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a452 : Sec :=
  ⟨"kr/civil/2026-03-17/article/452", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a453 : Sec :=
  ⟨"kr/civil/2026-03-17/article/453", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a454 : Sec :=
  ⟨"kr/civil/2026-03-17/article/454", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a455 : Sec :=
  ⟨"kr/civil/2026-03-17/article/455", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a456 : Sec :=
  ⟨"kr/civil/2026-03-17/article/456", .present, [("p/1", .present)]⟩

def civil_a457 : Sec :=
  ⟨"kr/civil/2026-03-17/article/457", .present, [("p/1", .present)]⟩

def civil_a458 : Sec :=
  ⟨"kr/civil/2026-03-17/article/458", .present, [("p/1", .present)]⟩

def civil_a459 : Sec :=
  ⟨"kr/civil/2026-03-17/article/459", .present, [("p/1", .present)]⟩

def civil_a460 : Sec :=
  ⟨"kr/civil/2026-03-17/article/460", .present, [("p/1", .present)]⟩

def civil_a461 : Sec :=
  ⟨"kr/civil/2026-03-17/article/461", .present, [("p/1", .present)]⟩

def civil_a462 : Sec :=
  ⟨"kr/civil/2026-03-17/article/462", .present, [("p/1", .present)]⟩

def civil_a463 : Sec :=
  ⟨"kr/civil/2026-03-17/article/463", .present, [("p/1", .present)]⟩

def civil_a464 : Sec :=
  ⟨"kr/civil/2026-03-17/article/464", .present, [("p/1", .present)]⟩

def civil_a465 : Sec :=
  ⟨"kr/civil/2026-03-17/article/465", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a466 : Sec :=
  ⟨"kr/civil/2026-03-17/article/466", .present, [("p/1", .present)]⟩

def civil_a467 : Sec :=
  ⟨"kr/civil/2026-03-17/article/467", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a468 : Sec :=
  ⟨"kr/civil/2026-03-17/article/468", .present, [("p/1", .present)]⟩

def civil_a469 : Sec :=
  ⟨"kr/civil/2026-03-17/article/469", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a470 : Sec :=
  ⟨"kr/civil/2026-03-17/article/470", .present, [("p/1", .present)]⟩

def civil_a471 : Sec :=
  ⟨"kr/civil/2026-03-17/article/471", .present, [("p/1", .present)]⟩

def civil_a472 : Sec :=
  ⟨"kr/civil/2026-03-17/article/472", .present, [("p/1", .present)]⟩

def civil_a473 : Sec :=
  ⟨"kr/civil/2026-03-17/article/473", .present, [("p/1", .present)]⟩

def civil_a474 : Sec :=
  ⟨"kr/civil/2026-03-17/article/474", .present, [("p/1", .present)]⟩

def civil_a475 : Sec :=
  ⟨"kr/civil/2026-03-17/article/475", .present, [("p/1", .present)]⟩

def civil_a476 : Sec :=
  ⟨"kr/civil/2026-03-17/article/476", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a477 : Sec :=
  ⟨"kr/civil/2026-03-17/article/477", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present)]⟩

def civil_a478 : Sec :=
  ⟨"kr/civil/2026-03-17/article/478", .present, [("p/1", .present)]⟩

def civil_a479 : Sec :=
  ⟨"kr/civil/2026-03-17/article/479", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a480 : Sec :=
  ⟨"kr/civil/2026-03-17/article/480", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a481 : Sec :=
  ⟨"kr/civil/2026-03-17/article/481", .present, [("p/1", .present)]⟩

def civil_a482 : Sec :=
  ⟨"kr/civil/2026-03-17/article/482", .present, [("p/1", .present), ("p/2", .present), ("p/2/i/1", .present), ("p/2/i/2", .present), ("p/2/i/3", .present), ("p/2/i/4", .present), ("p/2/i/5", .present)]⟩

def civil_a483 : Sec :=
  ⟨"kr/civil/2026-03-17/article/483", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a484 : Sec :=
  ⟨"kr/civil/2026-03-17/article/484", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a485 : Sec :=
  ⟨"kr/civil/2026-03-17/article/485", .present, [("p/1", .present)]⟩

def civil_a486 : Sec :=
  ⟨"kr/civil/2026-03-17/article/486", .present, [("p/1", .present)]⟩

def civil_a487 : Sec :=
  ⟨"kr/civil/2026-03-17/article/487", .present, [("p/1", .present)]⟩

def civil_a488 : Sec :=
  ⟨"kr/civil/2026-03-17/article/488", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a489 : Sec :=
  ⟨"kr/civil/2026-03-17/article/489", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a490 : Sec :=
  ⟨"kr/civil/2026-03-17/article/490", .present, [("p/1", .present)]⟩

def civil_a491 : Sec :=
  ⟨"kr/civil/2026-03-17/article/491", .present, [("p/1", .present)]⟩

def civil_a492 : Sec :=
  ⟨"kr/civil/2026-03-17/article/492", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a493 : Sec :=
  ⟨"kr/civil/2026-03-17/article/493", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a494 : Sec :=
  ⟨"kr/civil/2026-03-17/article/494", .present, [("p/1", .present)]⟩

def civil_a495 : Sec :=
  ⟨"kr/civil/2026-03-17/article/495", .present, [("p/1", .present)]⟩

def civil_a496 : Sec :=
  ⟨"kr/civil/2026-03-17/article/496", .present, [("p/1", .present)]⟩

def civil_a497 : Sec :=
  ⟨"kr/civil/2026-03-17/article/497", .present, [("p/1", .present)]⟩

def civil_a498 : Sec :=
  ⟨"kr/civil/2026-03-17/article/498", .present, [("p/1", .present)]⟩

def civil_a499 : Sec :=
  ⟨"kr/civil/2026-03-17/article/499", .present, [("p/1", .present)]⟩

def civil_a500 : Sec :=
  ⟨"kr/civil/2026-03-17/article/500", .present, [("p/1", .present)]⟩

def civil_a501 : Sec :=
  ⟨"kr/civil/2026-03-17/article/501", .present, [("p/1", .present)]⟩

def civil_a502 : Sec :=
  ⟨"kr/civil/2026-03-17/article/502", .present, [("p/1", .present)]⟩

def civil_a503 : Sec :=
  ⟨"kr/civil/2026-03-17/article/503", .present, [("p/1", .present)]⟩

def civil_a504 : Sec :=
  ⟨"kr/civil/2026-03-17/article/504", .present, [("p/1", .present)]⟩

def civil_a505 : Sec :=
  ⟨"kr/civil/2026-03-17/article/505", .present, [("p/1", .present)]⟩

def civil_a506 : Sec :=
  ⟨"kr/civil/2026-03-17/article/506", .present, [("p/1", .present)]⟩

def civil_a507 : Sec :=
  ⟨"kr/civil/2026-03-17/article/507", .present, [("p/1", .present)]⟩

def civil_a508 : Sec :=
  ⟨"kr/civil/2026-03-17/article/508", .present, [("p/1", .present)]⟩

def civil_a509 : Sec :=
  ⟨"kr/civil/2026-03-17/article/509", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a510 : Sec :=
  ⟨"kr/civil/2026-03-17/article/510", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a511 : Sec :=
  ⟨"kr/civil/2026-03-17/article/511", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present)]⟩

def civil_a512 : Sec :=
  ⟨"kr/civil/2026-03-17/article/512", .present, [("p/1", .present)]⟩

def civil_a513 : Sec :=
  ⟨"kr/civil/2026-03-17/article/513", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a514 : Sec :=
  ⟨"kr/civil/2026-03-17/article/514", .present, [("p/1", .present)]⟩

def civil_a515 : Sec :=
  ⟨"kr/civil/2026-03-17/article/515", .present, [("p/1", .present)]⟩

def civil_a516 : Sec :=
  ⟨"kr/civil/2026-03-17/article/516", .present, [("p/1", .present)]⟩

def civil_a517 : Sec :=
  ⟨"kr/civil/2026-03-17/article/517", .present, [("p/1", .present)]⟩

def civil_a518 : Sec :=
  ⟨"kr/civil/2026-03-17/article/518", .present, [("p/1", .present)]⟩

def civil_a519 : Sec :=
  ⟨"kr/civil/2026-03-17/article/519", .present, [("p/1", .present)]⟩

def civil_a520 : Sec :=
  ⟨"kr/civil/2026-03-17/article/520", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a521 : Sec :=
  ⟨"kr/civil/2026-03-17/article/521", .present, [("p/1", .present)]⟩

def civil_a522 : Sec :=
  ⟨"kr/civil/2026-03-17/article/522", .present, [("p/1", .present)]⟩

def civil_a523 : Sec :=
  ⟨"kr/civil/2026-03-17/article/523", .present, [("p/1", .present)]⟩

def civil_a524 : Sec :=
  ⟨"kr/civil/2026-03-17/article/524", .present, [("p/1", .present)]⟩

def civil_a525 : Sec :=
  ⟨"kr/civil/2026-03-17/article/525", .present, [("p/1", .present)]⟩

def civil_a526 : Sec :=
  ⟨"kr/civil/2026-03-17/article/526", .present, [("p/1", .present)]⟩

def civil_a527 : Sec :=
  ⟨"kr/civil/2026-03-17/article/527", .present, [("p/1", .present)]⟩

def civil_a528 : Sec :=
  ⟨"kr/civil/2026-03-17/article/528", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a529 : Sec :=
  ⟨"kr/civil/2026-03-17/article/529", .present, [("p/1", .present)]⟩

def civil_a530 : Sec :=
  ⟨"kr/civil/2026-03-17/article/530", .present, [("p/1", .present)]⟩

def civil_a531 : Sec :=
  ⟨"kr/civil/2026-03-17/article/531", .present, [("p/1", .present)]⟩

def civil_a532 : Sec :=
  ⟨"kr/civil/2026-03-17/article/532", .present, [("p/1", .present)]⟩

def civil_a533 : Sec :=
  ⟨"kr/civil/2026-03-17/article/533", .present, [("p/1", .present)]⟩

def civil_a534 : Sec :=
  ⟨"kr/civil/2026-03-17/article/534", .present, [("p/1", .present)]⟩

def civil_a535 : Sec :=
  ⟨"kr/civil/2026-03-17/article/535", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a536 : Sec :=
  ⟨"kr/civil/2026-03-17/article/536", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a537 : Sec :=
  ⟨"kr/civil/2026-03-17/article/537", .present, [("p/1", .present)]⟩

def civil_a538 : Sec :=
  ⟨"kr/civil/2026-03-17/article/538", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a539 : Sec :=
  ⟨"kr/civil/2026-03-17/article/539", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a540 : Sec :=
  ⟨"kr/civil/2026-03-17/article/540", .present, [("p/1", .present)]⟩

def civil_a541 : Sec :=
  ⟨"kr/civil/2026-03-17/article/541", .present, [("p/1", .present)]⟩

def civil_a542 : Sec :=
  ⟨"kr/civil/2026-03-17/article/542", .present, [("p/1", .present)]⟩

def civil_a543 : Sec :=
  ⟨"kr/civil/2026-03-17/article/543", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a544 : Sec :=
  ⟨"kr/civil/2026-03-17/article/544", .present, [("p/1", .present)]⟩

def civil_a545 : Sec :=
  ⟨"kr/civil/2026-03-17/article/545", .present, [("p/1", .present)]⟩

def civil_a546 : Sec :=
  ⟨"kr/civil/2026-03-17/article/546", .present, [("p/1", .present)]⟩

def civil_a547 : Sec :=
  ⟨"kr/civil/2026-03-17/article/547", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a548 : Sec :=
  ⟨"kr/civil/2026-03-17/article/548", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a549 : Sec :=
  ⟨"kr/civil/2026-03-17/article/549", .present, [("p/1", .present)]⟩

def civil_a550 : Sec :=
  ⟨"kr/civil/2026-03-17/article/550", .present, [("p/1", .present)]⟩

def civil_a551 : Sec :=
  ⟨"kr/civil/2026-03-17/article/551", .present, [("p/1", .present)]⟩

def civil_a552 : Sec :=
  ⟨"kr/civil/2026-03-17/article/552", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a553 : Sec :=
  ⟨"kr/civil/2026-03-17/article/553", .present, [("p/1", .present)]⟩

def civil_a554 : Sec :=
  ⟨"kr/civil/2026-03-17/article/554", .present, [("p/1", .present)]⟩

def civil_a555 : Sec :=
  ⟨"kr/civil/2026-03-17/article/555", .present, [("p/1", .present)]⟩

def civil_a556 : Sec :=
  ⟨"kr/civil/2026-03-17/article/556", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/2", .present)]⟩

def civil_a557 : Sec :=
  ⟨"kr/civil/2026-03-17/article/557", .present, [("p/1", .present)]⟩

def civil_a558 : Sec :=
  ⟨"kr/civil/2026-03-17/article/558", .present, [("p/1", .present)]⟩

def civil_a559 : Sec :=
  ⟨"kr/civil/2026-03-17/article/559", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a560 : Sec :=
  ⟨"kr/civil/2026-03-17/article/560", .present, [("p/1", .present)]⟩

def civil_a561 : Sec :=
  ⟨"kr/civil/2026-03-17/article/561", .present, [("p/1", .present)]⟩

def civil_a562 : Sec :=
  ⟨"kr/civil/2026-03-17/article/562", .present, [("p/1", .present)]⟩

def civil_a563 : Sec :=
  ⟨"kr/civil/2026-03-17/article/563", .present, [("p/1", .present)]⟩

def civil_a564 : Sec :=
  ⟨"kr/civil/2026-03-17/article/564", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a565 : Sec :=
  ⟨"kr/civil/2026-03-17/article/565", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a566 : Sec :=
  ⟨"kr/civil/2026-03-17/article/566", .present, [("p/1", .present)]⟩

def civil_a567 : Sec :=
  ⟨"kr/civil/2026-03-17/article/567", .present, [("p/1", .present)]⟩

def civil_a568 : Sec :=
  ⟨"kr/civil/2026-03-17/article/568", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a569 : Sec :=
  ⟨"kr/civil/2026-03-17/article/569", .present, [("p/1", .present)]⟩

def civil_a570 : Sec :=
  ⟨"kr/civil/2026-03-17/article/570", .present, [("p/1", .present)]⟩

def civil_a571 : Sec :=
  ⟨"kr/civil/2026-03-17/article/571", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a572 : Sec :=
  ⟨"kr/civil/2026-03-17/article/572", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a573 : Sec :=
  ⟨"kr/civil/2026-03-17/article/573", .present, [("p/1", .present)]⟩

def civil_a574 : Sec :=
  ⟨"kr/civil/2026-03-17/article/574", .present, [("p/1", .present)]⟩

def civil_a575 : Sec :=
  ⟨"kr/civil/2026-03-17/article/575", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a576 : Sec :=
  ⟨"kr/civil/2026-03-17/article/576", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a577 : Sec :=
  ⟨"kr/civil/2026-03-17/article/577", .present, [("p/1", .present)]⟩

def civil_a578 : Sec :=
  ⟨"kr/civil/2026-03-17/article/578", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a579 : Sec :=
  ⟨"kr/civil/2026-03-17/article/579", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a580 : Sec :=
  ⟨"kr/civil/2026-03-17/article/580", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a581 : Sec :=
  ⟨"kr/civil/2026-03-17/article/581", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a582 : Sec :=
  ⟨"kr/civil/2026-03-17/article/582", .present, [("p/1", .present)]⟩

def civil_a583 : Sec :=
  ⟨"kr/civil/2026-03-17/article/583", .present, [("p/1", .present)]⟩

def civil_a584 : Sec :=
  ⟨"kr/civil/2026-03-17/article/584", .present, [("p/1", .present)]⟩

def civil_a585 : Sec :=
  ⟨"kr/civil/2026-03-17/article/585", .present, [("p/1", .present)]⟩

def civil_a586 : Sec :=
  ⟨"kr/civil/2026-03-17/article/586", .present, [("p/1", .present)]⟩

def civil_a587 : Sec :=
  ⟨"kr/civil/2026-03-17/article/587", .present, [("p/1", .present)]⟩

def civil_a588 : Sec :=
  ⟨"kr/civil/2026-03-17/article/588", .present, [("p/1", .present)]⟩

def civil_a589 : Sec :=
  ⟨"kr/civil/2026-03-17/article/589", .present, [("p/1", .present)]⟩

def civil_a590 : Sec :=
  ⟨"kr/civil/2026-03-17/article/590", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a591 : Sec :=
  ⟨"kr/civil/2026-03-17/article/591", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a592 : Sec :=
  ⟨"kr/civil/2026-03-17/article/592", .present, [("p/1", .present)]⟩

def civil_a593 : Sec :=
  ⟨"kr/civil/2026-03-17/article/593", .present, [("p/1", .present)]⟩

def civil_a594 : Sec :=
  ⟨"kr/civil/2026-03-17/article/594", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a595 : Sec :=
  ⟨"kr/civil/2026-03-17/article/595", .present, [("p/1", .present)]⟩

def civil_a596 : Sec :=
  ⟨"kr/civil/2026-03-17/article/596", .present, [("p/1", .present)]⟩

def civil_a597 : Sec :=
  ⟨"kr/civil/2026-03-17/article/597", .present, [("p/1", .present)]⟩

def civil_a598 : Sec :=
  ⟨"kr/civil/2026-03-17/article/598", .present, [("p/1", .present)]⟩

def civil_a599 : Sec :=
  ⟨"kr/civil/2026-03-17/article/599", .present, [("p/1", .present)]⟩

def civil_a600 : Sec :=
  ⟨"kr/civil/2026-03-17/article/600", .present, [("p/1", .present)]⟩

def civil_a601 : Sec :=
  ⟨"kr/civil/2026-03-17/article/601", .present, [("p/1", .present)]⟩

def civil_a602 : Sec :=
  ⟨"kr/civil/2026-03-17/article/602", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a603 : Sec :=
  ⟨"kr/civil/2026-03-17/article/603", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a604 : Sec :=
  ⟨"kr/civil/2026-03-17/article/604", .present, [("p/1", .present)]⟩

def civil_a605 : Sec :=
  ⟨"kr/civil/2026-03-17/article/605", .present, [("p/1", .present)]⟩

def civil_a606 : Sec :=
  ⟨"kr/civil/2026-03-17/article/606", .present, [("p/1", .present)]⟩

def civil_a607 : Sec :=
  ⟨"kr/civil/2026-03-17/article/607", .present, [("p/1", .present)]⟩

def civil_a608 : Sec :=
  ⟨"kr/civil/2026-03-17/article/608", .present, [("p/1", .present)]⟩

def civil_a609 : Sec :=
  ⟨"kr/civil/2026-03-17/article/609", .present, [("p/1", .present)]⟩

def civil_a610 : Sec :=
  ⟨"kr/civil/2026-03-17/article/610", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a611 : Sec :=
  ⟨"kr/civil/2026-03-17/article/611", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a612 : Sec :=
  ⟨"kr/civil/2026-03-17/article/612", .present, [("p/1", .present)]⟩

def civil_a613 : Sec :=
  ⟨"kr/civil/2026-03-17/article/613", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a614 : Sec :=
  ⟨"kr/civil/2026-03-17/article/614", .present, [("p/1", .present)]⟩

def civil_a615 : Sec :=
  ⟨"kr/civil/2026-03-17/article/615", .present, [("p/1", .present)]⟩

def civil_a616 : Sec :=
  ⟨"kr/civil/2026-03-17/article/616", .present, [("p/1", .present)]⟩

def civil_a617 : Sec :=
  ⟨"kr/civil/2026-03-17/article/617", .present, [("p/1", .present)]⟩

def civil_a618 : Sec :=
  ⟨"kr/civil/2026-03-17/article/618", .present, [("p/1", .present)]⟩

def civil_a619 : Sec :=
  ⟨"kr/civil/2026-03-17/article/619", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present)]⟩

def civil_a620 : Sec :=
  ⟨"kr/civil/2026-03-17/article/620", .present, [("p/1", .present)]⟩

def civil_a621 : Sec :=
  ⟨"kr/civil/2026-03-17/article/621", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a622 : Sec :=
  ⟨"kr/civil/2026-03-17/article/622", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a623 : Sec :=
  ⟨"kr/civil/2026-03-17/article/623", .present, [("p/1", .present)]⟩

def civil_a624 : Sec :=
  ⟨"kr/civil/2026-03-17/article/624", .present, [("p/1", .present)]⟩

def civil_a625 : Sec :=
  ⟨"kr/civil/2026-03-17/article/625", .present, [("p/1", .present)]⟩

def civil_a626 : Sec :=
  ⟨"kr/civil/2026-03-17/article/626", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a627 : Sec :=
  ⟨"kr/civil/2026-03-17/article/627", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a628 : Sec :=
  ⟨"kr/civil/2026-03-17/article/628", .present, [("p/1", .present)]⟩

def civil_a629 : Sec :=
  ⟨"kr/civil/2026-03-17/article/629", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a630 : Sec :=
  ⟨"kr/civil/2026-03-17/article/630", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a631 : Sec :=
  ⟨"kr/civil/2026-03-17/article/631", .present, [("p/1", .present)]⟩

def civil_a632 : Sec :=
  ⟨"kr/civil/2026-03-17/article/632", .present, [("p/1", .present)]⟩

def civil_a633 : Sec :=
  ⟨"kr/civil/2026-03-17/article/633", .present, [("p/1", .present)]⟩

def civil_a634 : Sec :=
  ⟨"kr/civil/2026-03-17/article/634", .present, [("p/1", .present)]⟩

def civil_a635 : Sec :=
  ⟨"kr/civil/2026-03-17/article/635", .present, [("p/1", .present), ("p/2", .present), ("p/2/i/1", .present), ("p/2/i/2", .present)]⟩

def civil_a636 : Sec :=
  ⟨"kr/civil/2026-03-17/article/636", .present, [("p/1", .present)]⟩

def civil_a637 : Sec :=
  ⟨"kr/civil/2026-03-17/article/637", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a638 : Sec :=
  ⟨"kr/civil/2026-03-17/article/638", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a639 : Sec :=
  ⟨"kr/civil/2026-03-17/article/639", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a640 : Sec :=
  ⟨"kr/civil/2026-03-17/article/640", .present, [("p/1", .present)]⟩

def civil_a641 : Sec :=
  ⟨"kr/civil/2026-03-17/article/641", .present, [("p/1", .present)]⟩

def civil_a642 : Sec :=
  ⟨"kr/civil/2026-03-17/article/642", .present, [("p/1", .present)]⟩

def civil_a643 : Sec :=
  ⟨"kr/civil/2026-03-17/article/643", .present, [("p/1", .present)]⟩

def civil_a644 : Sec :=
  ⟨"kr/civil/2026-03-17/article/644", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a645 : Sec :=
  ⟨"kr/civil/2026-03-17/article/645", .present, [("p/1", .present)]⟩

def civil_a646 : Sec :=
  ⟨"kr/civil/2026-03-17/article/646", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a647 : Sec :=
  ⟨"kr/civil/2026-03-17/article/647", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a648 : Sec :=
  ⟨"kr/civil/2026-03-17/article/648", .present, [("p/1", .present)]⟩

def civil_a649 : Sec :=
  ⟨"kr/civil/2026-03-17/article/649", .present, [("p/1", .present)]⟩

def civil_a650 : Sec :=
  ⟨"kr/civil/2026-03-17/article/650", .present, [("p/1", .present)]⟩

def civil_a651 : Sec :=
  ⟨"kr/civil/2026-03-17/article/651", .deleted, [("p/1", .deleted)]⟩

def civil_a652 : Sec :=
  ⟨"kr/civil/2026-03-17/article/652", .present, [("p/1", .present)]⟩

def civil_a653 : Sec :=
  ⟨"kr/civil/2026-03-17/article/653", .present, [("p/1", .present)]⟩

def civil_a654 : Sec :=
  ⟨"kr/civil/2026-03-17/article/654", .present, [("p/1", .present)]⟩

def civil_a655 : Sec :=
  ⟨"kr/civil/2026-03-17/article/655", .present, [("p/1", .present)]⟩

def civil_a656 : Sec :=
  ⟨"kr/civil/2026-03-17/article/656", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a657 : Sec :=
  ⟨"kr/civil/2026-03-17/article/657", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a658 : Sec :=
  ⟨"kr/civil/2026-03-17/article/658", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a659 : Sec :=
  ⟨"kr/civil/2026-03-17/article/659", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a660 : Sec :=
  ⟨"kr/civil/2026-03-17/article/660", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a661 : Sec :=
  ⟨"kr/civil/2026-03-17/article/661", .present, [("p/1", .present)]⟩

def civil_a662 : Sec :=
  ⟨"kr/civil/2026-03-17/article/662", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a663 : Sec :=
  ⟨"kr/civil/2026-03-17/article/663", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a664 : Sec :=
  ⟨"kr/civil/2026-03-17/article/664", .present, [("p/1", .present)]⟩

def civil_a665 : Sec :=
  ⟨"kr/civil/2026-03-17/article/665", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a666 : Sec :=
  ⟨"kr/civil/2026-03-17/article/666", .present, [("p/1", .present)]⟩

def civil_a667 : Sec :=
  ⟨"kr/civil/2026-03-17/article/667", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a668 : Sec :=
  ⟨"kr/civil/2026-03-17/article/668", .present, [("p/1", .present)]⟩

def civil_a669 : Sec :=
  ⟨"kr/civil/2026-03-17/article/669", .present, [("p/1", .present)]⟩

def civil_a670 : Sec :=
  ⟨"kr/civil/2026-03-17/article/670", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a671 : Sec :=
  ⟨"kr/civil/2026-03-17/article/671", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a672 : Sec :=
  ⟨"kr/civil/2026-03-17/article/672", .present, [("p/1", .present)]⟩

def civil_a673 : Sec :=
  ⟨"kr/civil/2026-03-17/article/673", .present, [("p/1", .present)]⟩

def civil_a674 : Sec :=
  ⟨"kr/civil/2026-03-17/article/674", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a674_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/674_2", .present, [("p/1", .present)]⟩

def civil_a674_3 : Sec :=
  ⟨"kr/civil/2026-03-17/article/674_3", .present, [("p/1", .present)]⟩

def civil_a674_4 : Sec :=
  ⟨"kr/civil/2026-03-17/article/674_4", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a674_5 : Sec :=
  ⟨"kr/civil/2026-03-17/article/674_5", .present, [("p/1", .present)]⟩

def civil_a674_6 : Sec :=
  ⟨"kr/civil/2026-03-17/article/674_6", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a674_7 : Sec :=
  ⟨"kr/civil/2026-03-17/article/674_7", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a674_8 : Sec :=
  ⟨"kr/civil/2026-03-17/article/674_8", .present, [("p/1", .present)]⟩

def civil_a674_9 : Sec :=
  ⟨"kr/civil/2026-03-17/article/674_9", .present, [("p/1", .present)]⟩

def civil_a675 : Sec :=
  ⟨"kr/civil/2026-03-17/article/675", .present, [("p/1", .present)]⟩

def civil_a676 : Sec :=
  ⟨"kr/civil/2026-03-17/article/676", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a677 : Sec :=
  ⟨"kr/civil/2026-03-17/article/677", .present, [("p/1", .present)]⟩

def civil_a678 : Sec :=
  ⟨"kr/civil/2026-03-17/article/678", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present)]⟩

def civil_a679 : Sec :=
  ⟨"kr/civil/2026-03-17/article/679", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a680 : Sec :=
  ⟨"kr/civil/2026-03-17/article/680", .present, [("p/1", .present)]⟩

def civil_a681 : Sec :=
  ⟨"kr/civil/2026-03-17/article/681", .present, [("p/1", .present)]⟩

def civil_a682 : Sec :=
  ⟨"kr/civil/2026-03-17/article/682", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a683 : Sec :=
  ⟨"kr/civil/2026-03-17/article/683", .present, [("p/1", .present)]⟩

def civil_a684 : Sec :=
  ⟨"kr/civil/2026-03-17/article/684", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a685 : Sec :=
  ⟨"kr/civil/2026-03-17/article/685", .present, [("p/1", .present)]⟩

def civil_a686 : Sec :=
  ⟨"kr/civil/2026-03-17/article/686", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a687 : Sec :=
  ⟨"kr/civil/2026-03-17/article/687", .present, [("p/1", .present)]⟩

def civil_a688 : Sec :=
  ⟨"kr/civil/2026-03-17/article/688", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a689 : Sec :=
  ⟨"kr/civil/2026-03-17/article/689", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a690 : Sec :=
  ⟨"kr/civil/2026-03-17/article/690", .present, [("p/1", .present)]⟩

def civil_a691 : Sec :=
  ⟨"kr/civil/2026-03-17/article/691", .present, [("p/1", .present)]⟩

def civil_a692 : Sec :=
  ⟨"kr/civil/2026-03-17/article/692", .present, [("p/1", .present)]⟩

def civil_a693 : Sec :=
  ⟨"kr/civil/2026-03-17/article/693", .present, [("p/1", .present)]⟩

def civil_a694 : Sec :=
  ⟨"kr/civil/2026-03-17/article/694", .present, [("p/1", .present)]⟩

def civil_a695 : Sec :=
  ⟨"kr/civil/2026-03-17/article/695", .present, [("p/1", .present)]⟩

def civil_a696 : Sec :=
  ⟨"kr/civil/2026-03-17/article/696", .present, [("p/1", .present)]⟩

def civil_a697 : Sec :=
  ⟨"kr/civil/2026-03-17/article/697", .present, [("p/1", .present)]⟩

def civil_a698 : Sec :=
  ⟨"kr/civil/2026-03-17/article/698", .present, [("p/1", .present)]⟩

def civil_a699 : Sec :=
  ⟨"kr/civil/2026-03-17/article/699", .present, [("p/1", .present)]⟩

def civil_a700 : Sec :=
  ⟨"kr/civil/2026-03-17/article/700", .present, [("p/1", .present)]⟩

def civil_a701 : Sec :=
  ⟨"kr/civil/2026-03-17/article/701", .present, [("p/1", .present)]⟩

def civil_a702 : Sec :=
  ⟨"kr/civil/2026-03-17/article/702", .present, [("p/1", .present)]⟩

def civil_a703 : Sec :=
  ⟨"kr/civil/2026-03-17/article/703", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a704 : Sec :=
  ⟨"kr/civil/2026-03-17/article/704", .present, [("p/1", .present)]⟩

def civil_a705 : Sec :=
  ⟨"kr/civil/2026-03-17/article/705", .present, [("p/1", .present)]⟩

def civil_a706 : Sec :=
  ⟨"kr/civil/2026-03-17/article/706", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a707 : Sec :=
  ⟨"kr/civil/2026-03-17/article/707", .present, [("p/1", .present)]⟩

def civil_a708 : Sec :=
  ⟨"kr/civil/2026-03-17/article/708", .present, [("p/1", .present)]⟩

def civil_a709 : Sec :=
  ⟨"kr/civil/2026-03-17/article/709", .present, [("p/1", .present)]⟩

def civil_a710 : Sec :=
  ⟨"kr/civil/2026-03-17/article/710", .present, [("p/1", .present)]⟩

def civil_a711 : Sec :=
  ⟨"kr/civil/2026-03-17/article/711", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a712 : Sec :=
  ⟨"kr/civil/2026-03-17/article/712", .present, [("p/1", .present)]⟩

def civil_a713 : Sec :=
  ⟨"kr/civil/2026-03-17/article/713", .present, [("p/1", .present)]⟩

def civil_a714 : Sec :=
  ⟨"kr/civil/2026-03-17/article/714", .present, [("p/1", .present)]⟩

def civil_a715 : Sec :=
  ⟨"kr/civil/2026-03-17/article/715", .present, [("p/1", .present)]⟩

def civil_a716 : Sec :=
  ⟨"kr/civil/2026-03-17/article/716", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a717 : Sec :=
  ⟨"kr/civil/2026-03-17/article/717", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present)]⟩

def civil_a718 : Sec :=
  ⟨"kr/civil/2026-03-17/article/718", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a719 : Sec :=
  ⟨"kr/civil/2026-03-17/article/719", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a720 : Sec :=
  ⟨"kr/civil/2026-03-17/article/720", .present, [("p/1", .present)]⟩

def civil_a721 : Sec :=
  ⟨"kr/civil/2026-03-17/article/721", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a722 : Sec :=
  ⟨"kr/civil/2026-03-17/article/722", .present, [("p/1", .present)]⟩

def civil_a723 : Sec :=
  ⟨"kr/civil/2026-03-17/article/723", .present, [("p/1", .present)]⟩

def civil_a724 : Sec :=
  ⟨"kr/civil/2026-03-17/article/724", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a725 : Sec :=
  ⟨"kr/civil/2026-03-17/article/725", .present, [("p/1", .present)]⟩

def civil_a726 : Sec :=
  ⟨"kr/civil/2026-03-17/article/726", .present, [("p/1", .present)]⟩

def civil_a727 : Sec :=
  ⟨"kr/civil/2026-03-17/article/727", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a728 : Sec :=
  ⟨"kr/civil/2026-03-17/article/728", .present, [("p/1", .present)]⟩

def civil_a729 : Sec :=
  ⟨"kr/civil/2026-03-17/article/729", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a730 : Sec :=
  ⟨"kr/civil/2026-03-17/article/730", .present, [("p/1", .present)]⟩

def civil_a731 : Sec :=
  ⟨"kr/civil/2026-03-17/article/731", .present, [("p/1", .present)]⟩

def civil_a732 : Sec :=
  ⟨"kr/civil/2026-03-17/article/732", .present, [("p/1", .present)]⟩

def civil_a733 : Sec :=
  ⟨"kr/civil/2026-03-17/article/733", .present, [("p/1", .present)]⟩

def civil_a734 : Sec :=
  ⟨"kr/civil/2026-03-17/article/734", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a735 : Sec :=
  ⟨"kr/civil/2026-03-17/article/735", .present, [("p/1", .present)]⟩

def civil_a736 : Sec :=
  ⟨"kr/civil/2026-03-17/article/736", .present, [("p/1", .present)]⟩

def civil_a737 : Sec :=
  ⟨"kr/civil/2026-03-17/article/737", .present, [("p/1", .present)]⟩

def civil_a738 : Sec :=
  ⟨"kr/civil/2026-03-17/article/738", .present, [("p/1", .present)]⟩

def civil_a739 : Sec :=
  ⟨"kr/civil/2026-03-17/article/739", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a740 : Sec :=
  ⟨"kr/civil/2026-03-17/article/740", .present, [("p/1", .present)]⟩

def civil_a741 : Sec :=
  ⟨"kr/civil/2026-03-17/article/741", .present, [("p/1", .present)]⟩

def civil_a742 : Sec :=
  ⟨"kr/civil/2026-03-17/article/742", .present, [("p/1", .present)]⟩

def civil_a743 : Sec :=
  ⟨"kr/civil/2026-03-17/article/743", .present, [("p/1", .present)]⟩

def civil_a744 : Sec :=
  ⟨"kr/civil/2026-03-17/article/744", .present, [("p/1", .present)]⟩

def civil_a745 : Sec :=
  ⟨"kr/civil/2026-03-17/article/745", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a746 : Sec :=
  ⟨"kr/civil/2026-03-17/article/746", .present, [("p/1", .present)]⟩

def civil_a747 : Sec :=
  ⟨"kr/civil/2026-03-17/article/747", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a748 : Sec :=
  ⟨"kr/civil/2026-03-17/article/748", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a749 : Sec :=
  ⟨"kr/civil/2026-03-17/article/749", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a750 : Sec :=
  ⟨"kr/civil/2026-03-17/article/750", .present, [("p/1", .present)]⟩

def civil_a751 : Sec :=
  ⟨"kr/civil/2026-03-17/article/751", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a752 : Sec :=
  ⟨"kr/civil/2026-03-17/article/752", .present, [("p/1", .present)]⟩

def civil_a753 : Sec :=
  ⟨"kr/civil/2026-03-17/article/753", .present, [("p/1", .present)]⟩

def civil_a754 : Sec :=
  ⟨"kr/civil/2026-03-17/article/754", .present, [("p/1", .present)]⟩

def civil_a755 : Sec :=
  ⟨"kr/civil/2026-03-17/article/755", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a756 : Sec :=
  ⟨"kr/civil/2026-03-17/article/756", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a757 : Sec :=
  ⟨"kr/civil/2026-03-17/article/757", .present, [("p/1", .present)]⟩

def civil_a758 : Sec :=
  ⟨"kr/civil/2026-03-17/article/758", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a759 : Sec :=
  ⟨"kr/civil/2026-03-17/article/759", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a760 : Sec :=
  ⟨"kr/civil/2026-03-17/article/760", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a761 : Sec :=
  ⟨"kr/civil/2026-03-17/article/761", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a762 : Sec :=
  ⟨"kr/civil/2026-03-17/article/762", .present, [("p/1", .present)]⟩

def civil_a763 : Sec :=
  ⟨"kr/civil/2026-03-17/article/763", .present, [("p/1", .present)]⟩

def civil_a764 : Sec :=
  ⟨"kr/civil/2026-03-17/article/764", .present, [("p/1", .present)]⟩

def civil_a765 : Sec :=
  ⟨"kr/civil/2026-03-17/article/765", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a766 : Sec :=
  ⟨"kr/civil/2026-03-17/article/766", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a767 : Sec :=
  ⟨"kr/civil/2026-03-17/article/767", .present, [("p/1", .present)]⟩

def civil_a768 : Sec :=
  ⟨"kr/civil/2026-03-17/article/768", .present, [("p/1", .present)]⟩

def civil_a769 : Sec :=
  ⟨"kr/civil/2026-03-17/article/769", .present, [("p/1", .present)]⟩

def civil_a770 : Sec :=
  ⟨"kr/civil/2026-03-17/article/770", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a771 : Sec :=
  ⟨"kr/civil/2026-03-17/article/771", .present, [("p/1", .present)]⟩

def civil_a772 : Sec :=
  ⟨"kr/civil/2026-03-17/article/772", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a773 : Sec :=
  ⟨"kr/civil/2026-03-17/article/773", .deleted, [("p/1", .deleted)]⟩

def civil_a774 : Sec :=
  ⟨"kr/civil/2026-03-17/article/774", .deleted, [("p/1", .deleted)]⟩

def civil_a775 : Sec :=
  ⟨"kr/civil/2026-03-17/article/775", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a776 : Sec :=
  ⟨"kr/civil/2026-03-17/article/776", .present, [("p/1", .present)]⟩

def civil_a777 : Sec :=
  ⟨"kr/civil/2026-03-17/article/777", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present)]⟩

def civil_a778 : Sec :=
  ⟨"kr/civil/2026-03-17/article/778", .deleted, [("p/1", .deleted)]⟩

def civil_a779 : Sec :=
  ⟨"kr/civil/2026-03-17/article/779", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/2", .present)]⟩

def civil_a780 : Sec :=
  ⟨"kr/civil/2026-03-17/article/780", .deleted, [("p/1", .deleted)]⟩

def civil_a781 : Sec :=
  ⟨"kr/civil/2026-03-17/article/781", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present), ("p/6", .present)]⟩

def civil_a782 : Sec :=
  ⟨"kr/civil/2026-03-17/article/782", .deleted, [("p/1", .deleted)]⟩

def civil_a783 : Sec :=
  ⟨"kr/civil/2026-03-17/article/783", .deleted, [("p/1", .deleted)]⟩

def civil_a784 : Sec :=
  ⟨"kr/civil/2026-03-17/article/784", .deleted, [("p/1", .deleted)]⟩

def civil_a785 : Sec :=
  ⟨"kr/civil/2026-03-17/article/785", .deleted, [("p/1", .deleted)]⟩

def civil_a786 : Sec :=
  ⟨"kr/civil/2026-03-17/article/786", .deleted, [("p/1", .deleted)]⟩

def civil_a787 : Sec :=
  ⟨"kr/civil/2026-03-17/article/787", .deleted, [("p/1", .deleted)]⟩

def civil_a788 : Sec :=
  ⟨"kr/civil/2026-03-17/article/788", .deleted, [("p/1", .deleted)]⟩

def civil_a789 : Sec :=
  ⟨"kr/civil/2026-03-17/article/789", .deleted, [("p/1", .deleted)]⟩

def civil_a790 : Sec :=
  ⟨"kr/civil/2026-03-17/article/790", .deleted, [("p/1", .deleted)]⟩

def civil_a791 : Sec :=
  ⟨"kr/civil/2026-03-17/article/791", .deleted, [("p/1", .deleted)]⟩

def civil_a792 : Sec :=
  ⟨"kr/civil/2026-03-17/article/792", .deleted, [("p/1", .deleted)]⟩

def civil_a793 : Sec :=
  ⟨"kr/civil/2026-03-17/article/793", .deleted, [("p/1", .deleted)]⟩

def civil_a794 : Sec :=
  ⟨"kr/civil/2026-03-17/article/794", .deleted, [("p/1", .deleted)]⟩

def civil_a795 : Sec :=
  ⟨"kr/civil/2026-03-17/article/795", .deleted, [("p/1", .deleted)]⟩

def civil_a796 : Sec :=
  ⟨"kr/civil/2026-03-17/article/796", .deleted, [("p/1", .deleted)]⟩

def civil_a797 : Sec :=
  ⟨"kr/civil/2026-03-17/article/797", .deleted, [("p/1", .deleted)]⟩

def civil_a798 : Sec :=
  ⟨"kr/civil/2026-03-17/article/798", .deleted, [("p/1", .deleted)]⟩

def civil_a799 : Sec :=
  ⟨"kr/civil/2026-03-17/article/799", .deleted, [("p/1", .deleted)]⟩

def civil_a800 : Sec :=
  ⟨"kr/civil/2026-03-17/article/800", .present, [("p/1", .present)]⟩

def civil_a801 : Sec :=
  ⟨"kr/civil/2026-03-17/article/801", .present, [("p/1", .present)]⟩

def civil_a802 : Sec :=
  ⟨"kr/civil/2026-03-17/article/802", .present, [("p/1", .present)]⟩

def civil_a803 : Sec :=
  ⟨"kr/civil/2026-03-17/article/803", .present, [("p/1", .present)]⟩

def civil_a804 : Sec :=
  ⟨"kr/civil/2026-03-17/article/804", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present), ("p/1/i/5", .present), ("p/1/i/6", .present), ("p/1/i/7", .present), ("p/1/i/8", .present)]⟩

def civil_a805 : Sec :=
  ⟨"kr/civil/2026-03-17/article/805", .present, [("p/1", .present)]⟩

def civil_a806 : Sec :=
  ⟨"kr/civil/2026-03-17/article/806", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a807 : Sec :=
  ⟨"kr/civil/2026-03-17/article/807", .present, [("p/1", .present)]⟩

def civil_a808 : Sec :=
  ⟨"kr/civil/2026-03-17/article/808", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a809 : Sec :=
  ⟨"kr/civil/2026-03-17/article/809", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a810 : Sec :=
  ⟨"kr/civil/2026-03-17/article/810", .present, [("p/1", .present)]⟩

def civil_a811 : Sec :=
  ⟨"kr/civil/2026-03-17/article/811", .deleted, [("p/1", .deleted)]⟩

def civil_a812 : Sec :=
  ⟨"kr/civil/2026-03-17/article/812", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a813 : Sec :=
  ⟨"kr/civil/2026-03-17/article/813", .present, [("p/1", .present)]⟩

def civil_a814 : Sec :=
  ⟨"kr/civil/2026-03-17/article/814", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a815 : Sec :=
  ⟨"kr/civil/2026-03-17/article/815", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present)]⟩

def civil_a816 : Sec :=
  ⟨"kr/civil/2026-03-17/article/816", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present)]⟩

def civil_a817 : Sec :=
  ⟨"kr/civil/2026-03-17/article/817", .present, [("p/1", .present)]⟩

def civil_a818 : Sec :=
  ⟨"kr/civil/2026-03-17/article/818", .present, [("p/1", .present)]⟩

def civil_a819 : Sec :=
  ⟨"kr/civil/2026-03-17/article/819", .present, [("p/1", .present)]⟩

def civil_a820 : Sec :=
  ⟨"kr/civil/2026-03-17/article/820", .present, [("p/1", .present)]⟩

def civil_a821 : Sec :=
  ⟨"kr/civil/2026-03-17/article/821", .deleted, [("p/1", .deleted)]⟩

def civil_a822 : Sec :=
  ⟨"kr/civil/2026-03-17/article/822", .present, [("p/1", .present)]⟩

def civil_a823 : Sec :=
  ⟨"kr/civil/2026-03-17/article/823", .present, [("p/1", .present)]⟩

def civil_a824 : Sec :=
  ⟨"kr/civil/2026-03-17/article/824", .present, [("p/1", .present)]⟩

def civil_a824_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/824_2", .present, [("p/1", .present)]⟩

def civil_a825 : Sec :=
  ⟨"kr/civil/2026-03-17/article/825", .present, [("p/1", .present)]⟩

def civil_a826 : Sec :=
  ⟨"kr/civil/2026-03-17/article/826", .present, [("p/1", .present), ("p/2", .present), ("p/3", .deleted), ("p/4", .deleted)]⟩

def civil_a826_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/826_2", .present, [("p/1", .present)]⟩

def civil_a827 : Sec :=
  ⟨"kr/civil/2026-03-17/article/827", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a828 : Sec :=
  ⟨"kr/civil/2026-03-17/article/828", .deleted, [("p/1", .deleted)]⟩

def civil_a829 : Sec :=
  ⟨"kr/civil/2026-03-17/article/829", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present)]⟩

def civil_a830 : Sec :=
  ⟨"kr/civil/2026-03-17/article/830", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a831 : Sec :=
  ⟨"kr/civil/2026-03-17/article/831", .present, [("p/1", .present)]⟩

def civil_a832 : Sec :=
  ⟨"kr/civil/2026-03-17/article/832", .present, [("p/1", .present)]⟩

def civil_a833 : Sec :=
  ⟨"kr/civil/2026-03-17/article/833", .present, [("p/1", .present)]⟩

def civil_a834 : Sec :=
  ⟨"kr/civil/2026-03-17/article/834", .present, [("p/1", .present)]⟩

def civil_a835 : Sec :=
  ⟨"kr/civil/2026-03-17/article/835", .present, [("p/1", .present)]⟩

def civil_a836 : Sec :=
  ⟨"kr/civil/2026-03-17/article/836", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a836_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/836_2", .present, [("p/1", .present), ("p/2", .present), ("p/2/i/1", .present), ("p/2/i/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present)]⟩

def civil_a837 : Sec :=
  ⟨"kr/civil/2026-03-17/article/837", .present, [("p/1", .present), ("p/2", .present), ("p/2/i/1", .present), ("p/2/i/2", .present), ("p/2/i/3", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present), ("p/6", .present)]⟩

def civil_a837_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/837_2", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a838 : Sec :=
  ⟨"kr/civil/2026-03-17/article/838", .present, [("p/1", .present)]⟩

def civil_a839 : Sec :=
  ⟨"kr/civil/2026-03-17/article/839", .present, [("p/1", .present)]⟩

def civil_a839_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/839_2", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a839_3 : Sec :=
  ⟨"kr/civil/2026-03-17/article/839_3", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a840 : Sec :=
  ⟨"kr/civil/2026-03-17/article/840", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present), ("p/1/i/5", .present), ("p/1/i/6", .present)]⟩

def civil_a841 : Sec :=
  ⟨"kr/civil/2026-03-17/article/841", .present, [("p/1", .present)]⟩

def civil_a842 : Sec :=
  ⟨"kr/civil/2026-03-17/article/842", .present, [("p/1", .present)]⟩

def civil_a843 : Sec :=
  ⟨"kr/civil/2026-03-17/article/843", .present, [("p/1", .present)]⟩

def civil_a844 : Sec :=
  ⟨"kr/civil/2026-03-17/article/844", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a845 : Sec :=
  ⟨"kr/civil/2026-03-17/article/845", .present, [("p/1", .present)]⟩

def civil_a846 : Sec :=
  ⟨"kr/civil/2026-03-17/article/846", .present, [("p/1", .present)]⟩

def civil_a847 : Sec :=
  ⟨"kr/civil/2026-03-17/article/847", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a848 : Sec :=
  ⟨"kr/civil/2026-03-17/article/848", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a849 : Sec :=
  ⟨"kr/civil/2026-03-17/article/849", .present, [("p/1", .present)]⟩

def civil_a850 : Sec :=
  ⟨"kr/civil/2026-03-17/article/850", .present, [("p/1", .present)]⟩

def civil_a851 : Sec :=
  ⟨"kr/civil/2026-03-17/article/851", .present, [("p/1", .present)]⟩

def civil_a852 : Sec :=
  ⟨"kr/civil/2026-03-17/article/852", .present, [("p/1", .present)]⟩

def civil_a853 : Sec :=
  ⟨"kr/civil/2026-03-17/article/853", .deleted, [("p/1", .deleted)]⟩

def civil_a854 : Sec :=
  ⟨"kr/civil/2026-03-17/article/854", .present, [("p/1", .present)]⟩

def civil_a854_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/854_2", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a855 : Sec :=
  ⟨"kr/civil/2026-03-17/article/855", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a855_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/855_2", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a856 : Sec :=
  ⟨"kr/civil/2026-03-17/article/856", .present, [("p/1", .present)]⟩

def civil_a857 : Sec :=
  ⟨"kr/civil/2026-03-17/article/857", .present, [("p/1", .present)]⟩

def civil_a858 : Sec :=
  ⟨"kr/civil/2026-03-17/article/858", .present, [("p/1", .present)]⟩

def civil_a859 : Sec :=
  ⟨"kr/civil/2026-03-17/article/859", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a860 : Sec :=
  ⟨"kr/civil/2026-03-17/article/860", .present, [("p/1", .present)]⟩

def civil_a861 : Sec :=
  ⟨"kr/civil/2026-03-17/article/861", .present, [("p/1", .present)]⟩

def civil_a862 : Sec :=
  ⟨"kr/civil/2026-03-17/article/862", .present, [("p/1", .present)]⟩

def civil_a863 : Sec :=
  ⟨"kr/civil/2026-03-17/article/863", .present, [("p/1", .present)]⟩

def civil_a864 : Sec :=
  ⟨"kr/civil/2026-03-17/article/864", .present, [("p/1", .present)]⟩

def civil_a864_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/864_2", .present, [("p/1", .present)]⟩

def civil_a865 : Sec :=
  ⟨"kr/civil/2026-03-17/article/865", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a866 : Sec :=
  ⟨"kr/civil/2026-03-17/article/866", .present, [("p/1", .present)]⟩

def civil_a867 : Sec :=
  ⟨"kr/civil/2026-03-17/article/867", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a868 : Sec :=
  ⟨"kr/civil/2026-03-17/article/868", .deleted, [("p/1", .deleted)]⟩

def civil_a869 : Sec :=
  ⟨"kr/civil/2026-03-17/article/869", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/3/i/1", .present), ("p/3/i/2", .present), ("p/4", .present), ("p/5", .present)]⟩

def civil_a870 : Sec :=
  ⟨"kr/civil/2026-03-17/article/870", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/2", .present), ("p/2/i/1", .present), ("p/2/i/2", .present), ("p/3", .present)]⟩

def civil_a871 : Sec :=
  ⟨"kr/civil/2026-03-17/article/871", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a872 : Sec :=
  ⟨"kr/civil/2026-03-17/article/872", .deleted, [("p/1", .deleted)]⟩

def civil_a873 : Sec :=
  ⟨"kr/civil/2026-03-17/article/873", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a874 : Sec :=
  ⟨"kr/civil/2026-03-17/article/874", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a875 : Sec :=
  ⟨"kr/civil/2026-03-17/article/875", .deleted, [("p/1", .deleted)]⟩

def civil_a876 : Sec :=
  ⟨"kr/civil/2026-03-17/article/876", .deleted, [("p/1", .deleted)]⟩

def civil_a877 : Sec :=
  ⟨"kr/civil/2026-03-17/article/877", .present, [("p/1", .present)]⟩

def civil_a878 : Sec :=
  ⟨"kr/civil/2026-03-17/article/878", .present, [("p/1", .present)]⟩

def civil_a879 : Sec :=
  ⟨"kr/civil/2026-03-17/article/879", .deleted, [("p/1", .deleted)]⟩

def civil_a880 : Sec :=
  ⟨"kr/civil/2026-03-17/article/880", .deleted, [("p/1", .deleted)]⟩

def civil_a881 : Sec :=
  ⟨"kr/civil/2026-03-17/article/881", .present, [("p/1", .present)]⟩

def civil_a882 : Sec :=
  ⟨"kr/civil/2026-03-17/article/882", .present, [("p/1", .present)]⟩

def civil_a882_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/882_2", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a883 : Sec :=
  ⟨"kr/civil/2026-03-17/article/883", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present)]⟩

def civil_a884 : Sec :=
  ⟨"kr/civil/2026-03-17/article/884", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/2", .present)]⟩

def civil_a885 : Sec :=
  ⟨"kr/civil/2026-03-17/article/885", .present, [("p/1", .present)]⟩

def civil_a886 : Sec :=
  ⟨"kr/civil/2026-03-17/article/886", .present, [("p/1", .present)]⟩

def civil_a887 : Sec :=
  ⟨"kr/civil/2026-03-17/article/887", .present, [("p/1", .present)]⟩

def civil_a888 : Sec :=
  ⟨"kr/civil/2026-03-17/article/888", .present, [("p/1", .present)]⟩

def civil_a889 : Sec :=
  ⟨"kr/civil/2026-03-17/article/889", .present, [("p/1", .present)]⟩

def civil_a890 : Sec :=
  ⟨"kr/civil/2026-03-17/article/890", .deleted, [("p/1", .deleted)]⟩

def civil_a891 : Sec :=
  ⟨"kr/civil/2026-03-17/article/891", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a892 : Sec :=
  ⟨"kr/civil/2026-03-17/article/892", .deleted, [("p/1", .deleted)]⟩

def civil_a893 : Sec :=
  ⟨"kr/civil/2026-03-17/article/893", .present, [("p/1", .present)]⟩

def civil_a894 : Sec :=
  ⟨"kr/civil/2026-03-17/article/894", .present, [("p/1", .present)]⟩

def civil_a895 : Sec :=
  ⟨"kr/civil/2026-03-17/article/895", .deleted, [("p/1", .deleted)]⟩

def civil_a896 : Sec :=
  ⟨"kr/civil/2026-03-17/article/896", .present, [("p/1", .present)]⟩

def civil_a897 : Sec :=
  ⟨"kr/civil/2026-03-17/article/897", .present, [("p/1", .present)]⟩

def civil_a898 : Sec :=
  ⟨"kr/civil/2026-03-17/article/898", .present, [("p/1", .present)]⟩

def civil_a899 : Sec :=
  ⟨"kr/civil/2026-03-17/article/899", .deleted, [("p/1", .deleted)]⟩

def civil_a900 : Sec :=
  ⟨"kr/civil/2026-03-17/article/900", .deleted, [("p/1", .deleted)]⟩

def civil_a901 : Sec :=
  ⟨"kr/civil/2026-03-17/article/901", .deleted, [("p/1", .deleted)]⟩

def civil_a902 : Sec :=
  ⟨"kr/civil/2026-03-17/article/902", .present, [("p/1", .present)]⟩

def civil_a903 : Sec :=
  ⟨"kr/civil/2026-03-17/article/903", .present, [("p/1", .present)]⟩

def civil_a904 : Sec :=
  ⟨"kr/civil/2026-03-17/article/904", .present, [("p/1", .present)]⟩

def civil_a905 : Sec :=
  ⟨"kr/civil/2026-03-17/article/905", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present)]⟩

def civil_a906 : Sec :=
  ⟨"kr/civil/2026-03-17/article/906", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def civil_a907 : Sec :=
  ⟨"kr/civil/2026-03-17/article/907", .present, [("p/1", .present)]⟩

def civil_a908 : Sec :=
  ⟨"kr/civil/2026-03-17/article/908", .present, [("p/1", .present)]⟩

def civil_a908_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/908_2", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present), ("p/1/i/5", .present), ("p/2", .present), ("p/2/i/1", .present), ("p/2/i/2", .present), ("p/2/i/3", .present), ("p/3", .present)]⟩

def civil_a908_3 : Sec :=
  ⟨"kr/civil/2026-03-17/article/908_3", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a908_4 : Sec :=
  ⟨"kr/civil/2026-03-17/article/908_4", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a908_5 : Sec :=
  ⟨"kr/civil/2026-03-17/article/908_5", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/2", .present)]⟩

def civil_a908_6 : Sec :=
  ⟨"kr/civil/2026-03-17/article/908_6", .present, [("p/1", .present)]⟩

def civil_a908_7 : Sec :=
  ⟨"kr/civil/2026-03-17/article/908_7", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a908_8 : Sec :=
  ⟨"kr/civil/2026-03-17/article/908_8", .present, [("p/1", .present)]⟩

def civil_a909 : Sec :=
  ⟨"kr/civil/2026-03-17/article/909", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present), ("p/6", .present)]⟩

def civil_a909_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/909_2", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present), ("p/5/i/1", .present), ("p/5/i/2", .present), ("p/5/i/3", .present), ("p/6", .present)]⟩

def civil_a910 : Sec :=
  ⟨"kr/civil/2026-03-17/article/910", .present, [("p/1", .present)]⟩

def civil_a911 : Sec :=
  ⟨"kr/civil/2026-03-17/article/911", .present, [("p/1", .present)]⟩

def civil_a912 : Sec :=
  ⟨"kr/civil/2026-03-17/article/912", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a913 : Sec :=
  ⟨"kr/civil/2026-03-17/article/913", .present, [("p/1", .present)]⟩

def civil_a914 : Sec :=
  ⟨"kr/civil/2026-03-17/article/914", .present, [("p/1", .present)]⟩

def civil_a915 : Sec :=
  ⟨"kr/civil/2026-03-17/article/915", .deleted, [("p/1", .deleted)]⟩

def civil_a916 : Sec :=
  ⟨"kr/civil/2026-03-17/article/916", .present, [("p/1", .present)]⟩

def civil_a917 : Sec :=
  ⟨"kr/civil/2026-03-17/article/917", .deleted, [("p/1", .deleted)]⟩

def civil_a918 : Sec :=
  ⟨"kr/civil/2026-03-17/article/918", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def civil_a919 : Sec :=
  ⟨"kr/civil/2026-03-17/article/919", .present, [("p/1", .present)]⟩

def civil_a920 : Sec :=
  ⟨"kr/civil/2026-03-17/article/920", .present, [("p/1", .present)]⟩

def civil_a920_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/920_2", .present, [("p/1", .present)]⟩

def civil_a921 : Sec :=
  ⟨"kr/civil/2026-03-17/article/921", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a922 : Sec :=
  ⟨"kr/civil/2026-03-17/article/922", .present, [("p/1", .present)]⟩

def civil_a922_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/922_2", .present, [("p/1", .present)]⟩

def civil_a923 : Sec :=
  ⟨"kr/civil/2026-03-17/article/923", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a924 : Sec :=
  ⟨"kr/civil/2026-03-17/article/924", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a924_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/924_2", .present, [("p/1", .present)]⟩

def civil_a925 : Sec :=
  ⟨"kr/civil/2026-03-17/article/925", .present, [("p/1", .present)]⟩

def civil_a925_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/925_2", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a925_3 : Sec :=
  ⟨"kr/civil/2026-03-17/article/925_3", .present, [("p/1", .present)]⟩

def civil_a926 : Sec :=
  ⟨"kr/civil/2026-03-17/article/926", .present, [("p/1", .present)]⟩

def civil_a927 : Sec :=
  ⟨"kr/civil/2026-03-17/article/927", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a927_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/927_2", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/1_2", .present), ("p/1/i/1_3", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present), ("p/2", .present), ("p/2/i/1", .present), ("p/2/i/2", .present), ("p/2/i/3", .present)]⟩

def civil_a928 : Sec :=
  ⟨"kr/civil/2026-03-17/article/928", .present, [("p/1", .present)]⟩

def civil_a929 : Sec :=
  ⟨"kr/civil/2026-03-17/article/929", .present, [("p/1", .present)]⟩

def civil_a930 : Sec :=
  ⟨"kr/civil/2026-03-17/article/930", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a931 : Sec :=
  ⟨"kr/civil/2026-03-17/article/931", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a932 : Sec :=
  ⟨"kr/civil/2026-03-17/article/932", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a933 : Sec :=
  ⟨"kr/civil/2026-03-17/article/933", .deleted, [("p/1", .deleted)]⟩

def civil_a934 : Sec :=
  ⟨"kr/civil/2026-03-17/article/934", .deleted, [("p/1", .deleted)]⟩

def civil_a935 : Sec :=
  ⟨"kr/civil/2026-03-17/article/935", .deleted, [("p/1", .deleted)]⟩

def civil_a936 : Sec :=
  ⟨"kr/civil/2026-03-17/article/936", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def civil_a937 : Sec :=
  ⟨"kr/civil/2026-03-17/article/937", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present), ("p/1/i/5", .present), ("p/1/i/6", .present), ("p/1/i/7", .present), ("p/1/i/8", .present), ("p/1/i/9", .present)]⟩

def civil_a938 : Sec :=
  ⟨"kr/civil/2026-03-17/article/938", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def civil_a939 : Sec :=
  ⟨"kr/civil/2026-03-17/article/939", .present, [("p/1", .present)]⟩

def civil_a940 : Sec :=
  ⟨"kr/civil/2026-03-17/article/940", .present, [("p/1", .present)]⟩

def civil_a940_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/940_2", .present, [("p/1", .present)]⟩

def civil_a940_3 : Sec :=
  ⟨"kr/civil/2026-03-17/article/940_3", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a940_4 : Sec :=
  ⟨"kr/civil/2026-03-17/article/940_4", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a940_5 : Sec :=
  ⟨"kr/civil/2026-03-17/article/940_5", .present, [("p/1", .present)]⟩

def civil_a940_6 : Sec :=
  ⟨"kr/civil/2026-03-17/article/940_6", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a940_7 : Sec :=
  ⟨"kr/civil/2026-03-17/article/940_7", .present, [("p/1", .present)]⟩

def civil_a941 : Sec :=
  ⟨"kr/civil/2026-03-17/article/941", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a942 : Sec :=
  ⟨"kr/civil/2026-03-17/article/942", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a943 : Sec :=
  ⟨"kr/civil/2026-03-17/article/943", .present, [("p/1", .present)]⟩

def civil_a944 : Sec :=
  ⟨"kr/civil/2026-03-17/article/944", .present, [("p/1", .present)]⟩

def civil_a945 : Sec :=
  ⟨"kr/civil/2026-03-17/article/945", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .deleted), ("p/1/i/3", .present)]⟩

def civil_a946 : Sec :=
  ⟨"kr/civil/2026-03-17/article/946", .present, [("p/1", .present)]⟩

def civil_a947 : Sec :=
  ⟨"kr/civil/2026-03-17/article/947", .present, [("p/1", .present)]⟩

def civil_a947_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/947_2", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present)]⟩

def civil_a948 : Sec :=
  ⟨"kr/civil/2026-03-17/article/948", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a949 : Sec :=
  ⟨"kr/civil/2026-03-17/article/949", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a949_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/949_2", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a949_3 : Sec :=
  ⟨"kr/civil/2026-03-17/article/949_3", .present, [("p/1", .present)]⟩

def civil_a950 : Sec :=
  ⟨"kr/civil/2026-03-17/article/950", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present), ("p/1/i/5", .present), ("p/1/i/6", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a951 : Sec :=
  ⟨"kr/civil/2026-03-17/article/951", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a952 : Sec :=
  ⟨"kr/civil/2026-03-17/article/952", .present, [("p/1", .present)]⟩

def civil_a953 : Sec :=
  ⟨"kr/civil/2026-03-17/article/953", .present, [("p/1", .present)]⟩

def civil_a954 : Sec :=
  ⟨"kr/civil/2026-03-17/article/954", .present, [("p/1", .present)]⟩

def civil_a955 : Sec :=
  ⟨"kr/civil/2026-03-17/article/955", .present, [("p/1", .present)]⟩

def civil_a955_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/955_2", .present, [("p/1", .present)]⟩

def civil_a956 : Sec :=
  ⟨"kr/civil/2026-03-17/article/956", .present, [("p/1", .present)]⟩

def civil_a957 : Sec :=
  ⟨"kr/civil/2026-03-17/article/957", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a958 : Sec :=
  ⟨"kr/civil/2026-03-17/article/958", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a959 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959", .present, [("p/1", .present)]⟩

def civil_a959_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_2", .present, [("p/1", .present)]⟩

def civil_a959_3 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_3", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a959_4 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_4", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a959_5 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_5", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a959_6 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_6", .present, [("p/1", .present)]⟩

def civil_a959_7 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_7", .present, [("p/1", .present)]⟩

def civil_a959_8 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_8", .present, [("p/1", .present)]⟩

def civil_a959_9 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_9", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a959_10 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_10", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a959_11 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_11", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a959_12 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_12", .present, [("p/1", .present)]⟩

def civil_a959_13 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_13", .present, [("p/1", .present)]⟩

def civil_a959_14 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_14", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def civil_a959_15 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_15", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present)]⟩

def civil_a959_16 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_16", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a959_17 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_17", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a959_18 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_18", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a959_19 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_19", .present, [("p/1", .present)]⟩

def civil_a959_20 : Sec :=
  ⟨"kr/civil/2026-03-17/article/959_20", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a960 : Sec :=
  ⟨"kr/civil/2026-03-17/article/960", .deleted, [("p/1", .deleted)]⟩

def civil_a961 : Sec :=
  ⟨"kr/civil/2026-03-17/article/961", .deleted, [("p/1", .deleted)]⟩

def civil_a962 : Sec :=
  ⟨"kr/civil/2026-03-17/article/962", .deleted, [("p/1", .deleted)]⟩

def civil_a963 : Sec :=
  ⟨"kr/civil/2026-03-17/article/963", .deleted, [("p/1", .deleted)]⟩

def civil_a964 : Sec :=
  ⟨"kr/civil/2026-03-17/article/964", .deleted, [("p/1", .deleted)]⟩

def civil_a965 : Sec :=
  ⟨"kr/civil/2026-03-17/article/965", .deleted, [("p/1", .deleted)]⟩

def civil_a966 : Sec :=
  ⟨"kr/civil/2026-03-17/article/966", .deleted, [("p/1", .deleted)]⟩

def civil_a967 : Sec :=
  ⟨"kr/civil/2026-03-17/article/967", .deleted, [("p/1", .deleted)]⟩

def civil_a968 : Sec :=
  ⟨"kr/civil/2026-03-17/article/968", .deleted, [("p/1", .deleted)]⟩

def civil_a969 : Sec :=
  ⟨"kr/civil/2026-03-17/article/969", .deleted, [("p/1", .deleted)]⟩

def civil_a970 : Sec :=
  ⟨"kr/civil/2026-03-17/article/970", .deleted, [("p/1", .deleted)]⟩

def civil_a971 : Sec :=
  ⟨"kr/civil/2026-03-17/article/971", .deleted, [("p/1", .deleted)]⟩

def civil_a972 : Sec :=
  ⟨"kr/civil/2026-03-17/article/972", .deleted, [("p/1", .deleted)]⟩

def civil_a973 : Sec :=
  ⟨"kr/civil/2026-03-17/article/973", .deleted, [("p/1", .deleted)]⟩

def civil_a974 : Sec :=
  ⟨"kr/civil/2026-03-17/article/974", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .deleted), ("p/1/i/3", .present)]⟩

def civil_a975 : Sec :=
  ⟨"kr/civil/2026-03-17/article/975", .present, [("p/1", .present)]⟩

def civil_a976 : Sec :=
  ⟨"kr/civil/2026-03-17/article/976", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a977 : Sec :=
  ⟨"kr/civil/2026-03-17/article/977", .present, [("p/1", .present)]⟩

def civil_a978 : Sec :=
  ⟨"kr/civil/2026-03-17/article/978", .present, [("p/1", .present)]⟩

def civil_a979 : Sec :=
  ⟨"kr/civil/2026-03-17/article/979", .present, [("p/1", .present)]⟩

def civil_a980 : Sec :=
  ⟨"kr/civil/2026-03-17/article/980", .deleted, [("p/1", .deleted)]⟩

def civil_a981 : Sec :=
  ⟨"kr/civil/2026-03-17/article/981", .deleted, [("p/1", .deleted)]⟩

def civil_a982 : Sec :=
  ⟨"kr/civil/2026-03-17/article/982", .deleted, [("p/1", .deleted)]⟩

def civil_a983 : Sec :=
  ⟨"kr/civil/2026-03-17/article/983", .deleted, [("p/1", .deleted)]⟩

def civil_a984 : Sec :=
  ⟨"kr/civil/2026-03-17/article/984", .deleted, [("p/1", .deleted)]⟩

def civil_a985 : Sec :=
  ⟨"kr/civil/2026-03-17/article/985", .deleted, [("p/1", .deleted)]⟩

def civil_a986 : Sec :=
  ⟨"kr/civil/2026-03-17/article/986", .deleted, [("p/1", .deleted)]⟩

def civil_a987 : Sec :=
  ⟨"kr/civil/2026-03-17/article/987", .deleted, [("p/1", .deleted)]⟩

def civil_a988 : Sec :=
  ⟨"kr/civil/2026-03-17/article/988", .deleted, [("p/1", .deleted)]⟩

def civil_a989 : Sec :=
  ⟨"kr/civil/2026-03-17/article/989", .deleted, [("p/1", .deleted)]⟩

def civil_a990 : Sec :=
  ⟨"kr/civil/2026-03-17/article/990", .deleted, [("p/1", .deleted)]⟩

def civil_a991 : Sec :=
  ⟨"kr/civil/2026-03-17/article/991", .deleted, [("p/1", .deleted)]⟩

def civil_a992 : Sec :=
  ⟨"kr/civil/2026-03-17/article/992", .deleted, [("p/1", .deleted)]⟩

def civil_a993 : Sec :=
  ⟨"kr/civil/2026-03-17/article/993", .deleted, [("p/1", .deleted)]⟩

def civil_a994 : Sec :=
  ⟨"kr/civil/2026-03-17/article/994", .deleted, [("p/1", .deleted)]⟩

def civil_a995 : Sec :=
  ⟨"kr/civil/2026-03-17/article/995", .deleted, [("p/1", .deleted)]⟩

def civil_a996 : Sec :=
  ⟨"kr/civil/2026-03-17/article/996", .deleted, [("p/1", .deleted)]⟩

def civil_a997 : Sec :=
  ⟨"kr/civil/2026-03-17/article/997", .present, [("p/1", .present)]⟩

def civil_a998 : Sec :=
  ⟨"kr/civil/2026-03-17/article/998", .present, [("p/1", .present)]⟩

def civil_a998_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/998_2", .present, [("p/1", .present)]⟩

def civil_a999 : Sec :=
  ⟨"kr/civil/2026-03-17/article/999", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1000 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1000", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a1001 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1001", .present, [("p/1", .present)]⟩

def civil_a1002 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1002", .deleted, [("p/1", .deleted)]⟩

def civil_a1003 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1003", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1004 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1004", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present), ("p/1/i/5", .present)]⟩

def civil_a1004_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1004_2", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/2", .present), ("p/3", .present), ("p/3/i/1", .present), ("p/3/i/2", .present), ("p/4", .present), ("p/5", .present), ("p/6", .present), ("p/7", .present), ("p/8", .present)]⟩

def civil_a1005 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1005", .present, [("p/1", .present)]⟩

def civil_a1006 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1006", .present, [("p/1", .present)]⟩

def civil_a1007 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1007", .present, [("p/1", .present)]⟩

def civil_a1008 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1008", .present, [("p/1", .present)]⟩

def civil_a1008_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1008_2", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def civil_a1008_3 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1008_3", .present, [("p/1", .present)]⟩

def civil_a1009 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1009", .present, [("p/1", .present), ("p/2", .present), ("p/3", .deleted)]⟩

def civil_a1010 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1010", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1011 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1011", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1012 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1012", .present, [("p/1", .present)]⟩

def civil_a1013 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1013", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1014 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1014", .present, [("p/1", .present)]⟩

def civil_a1015 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1015", .present, [("p/1", .present)]⟩

def civil_a1016 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1016", .present, [("p/1", .present)]⟩

def civil_a1017 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1017", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1018 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1018", .present, [("p/1", .present)]⟩

def civil_a1019 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1019", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def civil_a1020 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1020", .present, [("p/1", .present)]⟩

def civil_a1021 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1021", .present, [("p/1", .present)]⟩

def civil_a1022 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1022", .present, [("p/1", .present)]⟩

def civil_a1023 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1023", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1024 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1024", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1025 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1025", .present, [("p/1", .present)]⟩

def civil_a1026 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1026", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present)]⟩

def civil_a1027 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1027", .present, [("p/1", .present)]⟩

def civil_a1028 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1028", .present, [("p/1", .present)]⟩

def civil_a1029 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1029", .present, [("p/1", .present)]⟩

def civil_a1030 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1030", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1031 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1031", .present, [("p/1", .present)]⟩

def civil_a1032 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1032", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1033 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1033", .present, [("p/1", .present)]⟩

def civil_a1034 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1034", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1035 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1035", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1036 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1036", .present, [("p/1", .present)]⟩

def civil_a1037 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1037", .present, [("p/1", .present)]⟩

def civil_a1038 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1038", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a1039 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1039", .present, [("p/1", .present)]⟩

def civil_a1040 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1040", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a1041 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1041", .present, [("p/1", .present)]⟩

def civil_a1042 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1042", .present, [("p/1", .present)]⟩

def civil_a1043 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1043", .present, [("p/1", .present)]⟩

def civil_a1044 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1044", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1045 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1045", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1046 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1046", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1047 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1047", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1048 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1048", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1049 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1049", .present, [("p/1", .present)]⟩

def civil_a1050 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1050", .present, [("p/1", .present)]⟩

def civil_a1051 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1051", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a1052 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1052", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1053 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1053", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1054 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1054", .present, [("p/1", .present)]⟩

def civil_a1055 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1055", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1056 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1056", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1057 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1057", .present, [("p/1", .present)]⟩

def civil_a1057_2 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1057_2", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1058 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1058", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1059 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1059", .present, [("p/1", .present)]⟩

def civil_a1060 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1060", .present, [("p/1", .present)]⟩

def civil_a1061 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1061", .present, [("p/1", .present)]⟩

def civil_a1062 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1062", .present, [("p/1", .present)]⟩

def civil_a1063 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1063", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1064 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1064", .present, [("p/1", .present)]⟩

def civil_a1065 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1065", .present, [("p/1", .present)]⟩

def civil_a1066 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1066", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1067 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1067", .present, [("p/1", .present)]⟩

def civil_a1068 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1068", .present, [("p/1", .present)]⟩

def civil_a1069 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1069", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1070 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1070", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a1071 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1071", .present, [("p/1", .present)]⟩

def civil_a1072 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1072", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/2", .present)]⟩

def civil_a1073 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1073", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1074 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1074", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1075 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1075", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1076 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1076", .present, [("p/1", .present)]⟩

def civil_a1077 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1077", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1078 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1078", .present, [("p/1", .present)]⟩

def civil_a1079 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1079", .present, [("p/1", .present)]⟩

def civil_a1080 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1080", .present, [("p/1", .present)]⟩

def civil_a1081 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1081", .present, [("p/1", .present)]⟩

def civil_a1082 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1082", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1083 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1083", .present, [("p/1", .present)]⟩

def civil_a1084 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1084", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1085 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1085", .present, [("p/1", .present)]⟩

def civil_a1086 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1086", .present, [("p/1", .present)]⟩

def civil_a1087 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1087", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1088 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1088", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1089 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1089", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1090 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1090", .present, [("p/1", .present)]⟩

def civil_a1091 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1091", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1092 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1092", .present, [("p/1", .present)]⟩

def civil_a1093 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1093", .present, [("p/1", .present)]⟩

def civil_a1094 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1094", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1095 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1095", .present, [("p/1", .present)]⟩

def civil_a1096 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1096", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1097 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1097", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def civil_a1098 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1098", .present, [("p/1", .present)]⟩

def civil_a1099 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1099", .present, [("p/1", .present)]⟩

def civil_a1100 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1100", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1101 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1101", .present, [("p/1", .present)]⟩

def civil_a1102 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1102", .present, [("p/1", .present)]⟩

def civil_a1103 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1103", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1104 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1104", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1105 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1105", .present, [("p/1", .present)]⟩

def civil_a1106 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1106", .present, [("p/1", .present)]⟩

def civil_a1107 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1107", .present, [("p/1", .present)]⟩

def civil_a1108 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1108", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1109 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1109", .present, [("p/1", .present)]⟩

def civil_a1110 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1110", .present, [("p/1", .present)]⟩

def civil_a1111 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1111", .present, [("p/1", .present)]⟩

def civil_a1112 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1112", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .deleted)]⟩

def civil_a1113 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1113", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1114 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1114", .present, [("p/1", .present)]⟩

def civil_a1115 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1115", .present, [("p/1", .present), ("p/2", .present)]⟩

def civil_a1116 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1116", .present, [("p/1", .present)]⟩

def civil_a1117 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1117", .present, [("p/1", .present)]⟩

def civil_a1118 : Sec :=
  ⟨"kr/civil/2026-03-17/article/1118", .present, [("p/1", .present)]⟩

-- 중재법; 선택한 본문 시행일 2025-10-01; https://www.law.go.kr/LSW/lsInfoP.do?lsiSeq=276293&efYd=20251001

def arbitration_a1 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/1", .present, [("p/1", .present)]⟩

def arbitration_a2 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/2", .present, [("p/1", .present), ("p/2", .present)]⟩

def arbitration_a3 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/3", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present)]⟩

def arbitration_a4 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/4", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def arbitration_a5 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/5", .present, [("p/1", .present)]⟩

def arbitration_a6 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/6", .present, [("p/1", .present)]⟩

def arbitration_a7 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/7", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/1/i/4", .present), ("p/1/i/4_2", .present), ("p/1/i/5", .present), ("p/2", .present), ("p/3", .present), ("p/3/i/1", .present), ("p/3/i/2", .present), ("p/4", .present), ("p/4/i/1", .present), ("p/4/i/2", .present), ("p/4/i/3", .present), ("p/4/i/4", .present)]⟩

def arbitration_a8 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/8", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/3/i/1", .present), ("p/3/i/2", .present), ("p/3/i/3", .present), ("p/4", .present)]⟩

def arbitration_a9 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/9", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def arbitration_a10 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/10", .present, [("p/1", .present)]⟩

def arbitration_a11 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/11", .present, [("p/1", .present), ("p/2", .present)]⟩

def arbitration_a12 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/12", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/3/i/1", .present), ("p/3/i/2", .present), ("p/4", .present), ("p/4/i/1", .present), ("p/4/i/2", .present), ("p/4/i/3", .present), ("p/5", .present)]⟩

def arbitration_a13 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/13", .present, [("p/1", .present), ("p/2", .present)]⟩

def arbitration_a14 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/14", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def arbitration_a15 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/15", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def arbitration_a16 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/16", .present, [("p/1", .present)]⟩

def arbitration_a17 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/17", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present), ("p/6", .present), ("p/7", .present), ("p/8", .present), ("p/9", .present)]⟩

def arbitration_a18 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/18", .present, [("p/1", .present), ("p/2", .present), ("p/2/i/1", .present), ("p/2/i/2", .present), ("p/2/i/3", .present), ("p/2/i/4", .present)]⟩

def arbitration_a18_2 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/18_2", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/2", .present)]⟩

def arbitration_a18_3 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/18_3", .present, [("p/1", .present)]⟩

def arbitration_a18_4 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/18_4", .present, [("p/1", .present)]⟩

def arbitration_a18_5 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/18_5", .present, [("p/1", .present)]⟩

def arbitration_a18_6 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/18_6", .present, [("p/1", .present), ("p/2", .present)]⟩

def arbitration_a18_7 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/18_7", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def arbitration_a18_8 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/18_8", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/1/m/가", .present), ("p/1/i/1/m/가/s/1", .present), ("p/1/i/1/m/가/s/2", .present), ("p/1/i/1/m/가/s/3", .present), ("p/1/i/1/m/나", .present), ("p/1/i/1/m/다", .present), ("p/1/i/2", .present), ("p/1/i/2/m/가", .present), ("p/1/i/2/m/나", .present), ("p/2", .present), ("p/3", .present)]⟩

def arbitration_a19 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/19", .present, [("p/1", .present)]⟩

def arbitration_a20 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/20", .present, [("p/1", .present), ("p/2", .present)]⟩

def arbitration_a21 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/21", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def arbitration_a22 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/22", .present, [("p/1", .present), ("p/2", .present)]⟩

def arbitration_a23 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/23", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def arbitration_a24 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/24", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def arbitration_a25 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/25", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def arbitration_a26 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/26", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def arbitration_a27 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/27", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def arbitration_a28 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/28", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present), ("p/6", .present)]⟩

def arbitration_a29 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/29", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def arbitration_a30 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/30", .present, [("p/1", .present)]⟩

def arbitration_a31 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/31", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present)]⟩

def arbitration_a32 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/32", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present)]⟩

def arbitration_a33 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/33", .present, [("p/1", .present), ("p/2", .present), ("p/2/i/1", .present), ("p/2/i/2", .present), ("p/2/i/3", .present), ("p/3", .present)]⟩

def arbitration_a34 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/34", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/2", .present), ("p/1/i/3", .present), ("p/2", .present), ("p/3", .present), ("p/4", .present), ("p/5", .present), ("p/6", .present)]⟩

def arbitration_a34_2 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/34_2", .present, [("p/1", .present)]⟩

def arbitration_a34_3 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/34_3", .present, [("p/1", .present)]⟩

def arbitration_a35 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/35", .present, [("p/1", .present)]⟩

def arbitration_a36 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/36", .present, [("p/1", .present), ("p/2", .present), ("p/2/i/1", .present), ("p/2/i/1/m/가", .present), ("p/2/i/1/m/나", .present), ("p/2/i/1/m/다", .present), ("p/2/i/1/m/라", .present), ("p/2/i/2", .present), ("p/2/i/2/m/가", .present), ("p/2/i/2/m/나", .present), ("p/3", .present), ("p/4", .present)]⟩

def arbitration_a37 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/37", .present, [("p/1", .present), ("p/2", .present), ("p/3", .present), ("p/3/i/1", .deleted), ("p/3/i/2", .deleted), ("p/4", .present), ("p/5", .present), ("p/6", .present), ("p/7", .present), ("p/8", .present)]⟩

def arbitration_a38 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/38", .present, [("p/1", .present), ("p/1/i/1", .present), ("p/1/i/1/m/가", .present), ("p/1/i/1/m/나", .present), ("p/1/i/1/m/나/s/1", .present), ("p/1/i/1/m/나/s/2", .present), ("p/1/i/2", .present)]⟩

def arbitration_a39 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/39", .present, [("p/1", .present), ("p/2", .present)]⟩

def arbitration_a40 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/40", .present, [("p/1", .present)]⟩

def arbitration_a41 : Sec :=
  ⟨"kr/arbitration/2025-10-01/article/41", .present, [("p/1", .present)]⟩

end KrLaw.Generated

end

-- 원본 KrLaw/Generated/RefsConstitution.lean
-- SHA-256 2552ec8df4224bb7d9a9b5a8eb9b668747b5b0654152406d15d89defcd0b9e91
section

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace KrLaw.Generated
open KrLaw.Structure

def constitution_refs_000 : List Ref := [
  ⟨⟨constitution_a53, "p/2", some 1⟩, ⟨constitution_a53, "p/1", some 0⟩⟩,
  ⟨⟨constitution_a53, "p/5", some 4⟩, ⟨constitution_a53, "p/1", some 0⟩⟩,
  ⟨⟨constitution_a53, "p/6", some 5⟩, ⟨constitution_a53, "p/4", some 3⟩⟩,
  ⟨⟨constitution_a53, "p/6", some 5⟩, ⟨constitution_a53, "p/5", some 4⟩⟩,
  ⟨⟨constitution_a53, "p/6", some 5⟩, ⟨constitution_a53, "p/5", some 4⟩⟩,
  ⟨⟨constitution_a53, "p/6", some 5⟩, ⟨constitution_a53, "p/4", some 3⟩⟩,
  ⟨⟨constitution_a63, "p/2", some 1⟩, ⟨constitution_a63, "p/1", some 0⟩⟩,
  ⟨⟨constitution_a64, "p/4", some 3⟩, ⟨constitution_a64, "p/2", some 1⟩⟩,
  ⟨⟨constitution_a64, "p/4", some 3⟩, ⟨constitution_a64, "p/3", some 2⟩⟩,
  ⟨⟨constitution_a65, "p/2", some 1⟩, ⟨constitution_a65, "p/1", some 0⟩⟩,
  ⟨⟨constitution_a67, "p/2", some 1⟩, ⟨constitution_a67, "p/1", some 0⟩⟩,
  ⟨⟨constitution_a76, "p/3", some 2⟩, ⟨constitution_a76, "p/1", some 0⟩⟩,
  ⟨⟨constitution_a76, "p/3", some 2⟩, ⟨constitution_a76, "p/2", some 1⟩⟩,
  ⟨⟨constitution_a76, "p/4", some 3⟩, ⟨constitution_a76, "p/3", some 2⟩⟩,
  ⟨⟨constitution_a76, "p/5", some 4⟩, ⟨constitution_a76, "p/3", some 2⟩⟩,
  ⟨⟨constitution_a76, "p/5", some 4⟩, ⟨constitution_a76, "p/4", some 3⟩⟩,
  ⟨⟨constitution_a111, "p/3", some 7⟩, ⟨constitution_a111, "p/2", some 6⟩⟩,
  ⟨⟨constitution_a115, "p/2", some 1⟩, ⟨constitution_a115, "p/1", some 0⟩⟩,
  ⟨⟨constitution_a127, "p/3", some 2⟩, ⟨constitution_a127, "p/1", some 0⟩⟩,
  ⟨⟨constitution_a130, "p/3", some 2⟩, ⟨constitution_a130, "p/2", some 1⟩⟩
]

theorem constitution_refs_000_checked : constitution_refs_000.all Ref.ok = true := by decide +kernel

theorem constitution_refs_000_sound : ∀ r ∈ constitution_refs_000, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound constitution_refs_000_checked

end KrLaw.Generated

end

-- 원본 KrLaw/Generated/RefsCivil.lean
-- SHA-256 680707c3d251f1eb15645f5dedf1e24076c07a7be5b1992a02755277e8ccdc1c
section

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace KrLaw.Generated
open KrLaw.Structure

def civil_refs_000 : List Ref := [
  ⟨⟨civil_a5, "p/2", some 1⟩, ⟨civil_a5, "p/1", some 0⟩⟩,
  ⟨⟨civil_a8, "p/2", some 1⟩, ⟨civil_a8, "p/1", some 0⟩⟩,
  ⟨⟨civil_a10, "p/2", some 1⟩, ⟨civil_a10, "p/1", some 0⟩⟩,
  ⟨⟨civil_a10, "p/3", some 2⟩, ⟨civil_a10, "p/2", some 1⟩⟩,
  ⟨⟨civil_a10, "p/4", some 3⟩, ⟨civil_a10, "p/1", some 0⟩⟩,
  ⟨⟨civil_a12, "p/2", some 1⟩, ⟨civil_a9, "p/2", some 1⟩⟩,
  ⟨⟨civil_a13, "p/2", some 1⟩, ⟨civil_a13, "p/1", some 0⟩⟩,
  ⟨⟨civil_a15, "p/2", some 1⟩, ⟨civil_a15, "p/1", some 0⟩⟩,
  ⟨⟨civil_a16, "p/3", some 2⟩, ⟨civil_a16, "p/1", some 0⟩⟩,
  ⟨⟨civil_a16, "p/3", some 2⟩, ⟨civil_a16, "p/2", some 1⟩⟩,
  ⟨⟨civil_a17, "p/2", some 1⟩, ⟨civil_a17, "p/1", some 0⟩⟩,
  ⟨⟨civil_a22, "p/2", some 1⟩, ⟨civil_a22, "p/1", some 0⟩⟩,
  ⟨⟨civil_a25, "p/1", some 0⟩, ⟨civil_a118, "", none⟩⟩,
  ⟨⟨civil_a27, "p/2", some 1⟩, ⟨civil_a27, "p/1", some 0⟩⟩,
  ⟨⟨civil_a28, "p/1", some 0⟩, ⟨civil_a27, "", none⟩⟩,
  ⟨⟨civil_a29, "p/1", some 0⟩, ⟨civil_a28, "", none⟩⟩,
  ⟨⟨civil_a39, "p/2", some 1⟩, ⟨civil_a39, "p/1", some 0⟩⟩,
  ⟨⟨civil_a43, "p/1", some 0⟩, ⟨civil_a40, "p/1/i/1", some 1⟩⟩,
  ⟨⟨civil_a43, "p/1", some 0⟩, ⟨civil_a40, "p/1/i/5", some 5⟩⟩,
  ⟨⟨civil_a45, "p/2", some 1⟩, ⟨civil_a45, "p/1", some 0⟩⟩,
  ⟨⟨civil_a45, "p/3", some 2⟩, ⟨civil_a42, "p/2", some 1⟩⟩,
  ⟨⟨civil_a49, "p/2", some 1⟩, ⟨civil_a49, "p/1", some 0⟩⟩,
  ⟨⟨civil_a52, "p/1", some 0⟩, ⟨civil_a49, "p/2", some 1⟩⟩,
  ⟨⟨civil_a60_2, "p/1", some 0⟩, ⟨civil_a52_2, "", none⟩⟩,
  ⟨⟨civil_a60_2, "p/2", some 1⟩, ⟨civil_a60_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a64, "p/1", some 0⟩, ⟨civil_a63, "", none⟩⟩,
  ⟨⟨civil_a70, "p/3", some 2⟩, ⟨civil_a70, "p/2", some 1⟩⟩,
  ⟨⟨civil_a72, "p/1", some 0⟩, ⟨civil_a71, "", none⟩⟩,
  ⟨⟨civil_a75, "p/2", some 1⟩, ⟨civil_a73, "p/2", some 1⟩⟩,
  ⟨⟨civil_a83, "p/1", some 0⟩, ⟨civil_a82, "", none⟩⟩,
  ⟨⟨civil_a85, "p/2", some 4⟩, ⟨civil_a85, "p/1", some 0⟩⟩,
  ⟨⟨civil_a85, "p/2", some 4⟩, ⟨civil_a52, "", none⟩⟩
]

theorem civil_refs_000_checked : civil_refs_000.all Ref.ok = true := by decide +kernel

theorem civil_refs_000_sound : ∀ r ∈ civil_refs_000, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_000_checked

def civil_refs_001 : List Ref := [
  ⟨⟨civil_a86, "p/1", some 0⟩, ⟨civil_a85, "p/1", some 0⟩⟩,
  ⟨⟨civil_a87, "p/2", some 4⟩, ⟨civil_a87, "p/1", some 0⟩⟩,
  ⟨⟨civil_a88, "p/2", some 1⟩, ⟨civil_a88, "p/1", some 0⟩⟩,
  ⟨⟨civil_a88, "p/3", some 2⟩, ⟨civil_a88, "p/1", some 0⟩⟩,
  ⟨⟨civil_a90, "p/1", some 0⟩, ⟨civil_a88, "p/1", some 0⟩⟩,
  ⟨⟨civil_a91, "p/2", some 1⟩, ⟨civil_a91, "p/1", some 0⟩⟩,
  ⟨⟨civil_a93, "p/3", some 2⟩, ⟨civil_a88, "p/3", some 2⟩⟩,
  ⟨⟨civil_a93, "p/3", some 2⟩, ⟨civil_a88, "p/1", some 0⟩⟩,
  ⟨⟨civil_a96, "p/1", some 0⟩, ⟨civil_a58, "p/2", some 1⟩⟩,
  ⟨⟨civil_a96, "p/1", some 0⟩, ⟨civil_a59, "", none⟩⟩,
  ⟨⟨civil_a96, "p/1", some 0⟩, ⟨civil_a62, "", none⟩⟩,
  ⟨⟨civil_a96, "p/1", some 0⟩, ⟨civil_a64, "", none⟩⟩,
  ⟨⟨civil_a96, "p/1", some 0⟩, ⟨civil_a65, "", none⟩⟩,
  ⟨⟨civil_a96, "p/1", some 0⟩, ⟨civil_a70, "", none⟩⟩,
  ⟨⟨civil_a97, "p/1/i/2", some 2⟩, ⟨civil_a55, "", none⟩⟩,
  ⟨⟨civil_a97, "p/1/i/3", some 3⟩, ⟨civil_a37, "", none⟩⟩,
  ⟨⟨civil_a97, "p/1/i/3", some 3⟩, ⟨civil_a95, "", none⟩⟩,
  ⟨⟨civil_a97, "p/1/i/5", some 5⟩, ⟨civil_a76, "", none⟩⟩,
  ⟨⟨civil_a97, "p/1/i/5", some 5⟩, ⟨civil_a90, "", none⟩⟩,
  ⟨⟨civil_a97, "p/1/i/6", some 6⟩, ⟨civil_a79, "", none⟩⟩,
  ⟨⟨civil_a97, "p/1/i/6", some 6⟩, ⟨civil_a93, "", none⟩⟩,
  ⟨⟨civil_a97, "p/1/i/7", some 7⟩, ⟨civil_a88, "", none⟩⟩,
  ⟨⟨civil_a97, "p/1/i/7", some 7⟩, ⟨civil_a93, "", none⟩⟩,
  ⟨⟨civil_a107, "p/2", some 1⟩, ⟨civil_a107, "p/1", some 0⟩⟩,
  ⟨⟨civil_a108, "p/2", some 1⟩, ⟨civil_a108, "p/1", some 0⟩⟩,
  ⟨⟨civil_a109, "p/2", some 1⟩, ⟨civil_a109, "p/1", some 0⟩⟩,
  ⟨⟨civil_a114, "p/2", some 1⟩, ⟨civil_a114, "p/1", some 0⟩⟩,
  ⟨⟨civil_a115, "p/1", some 0⟩, ⟨civil_a114, "p/1", some 0⟩⟩,
  ⟨⟨civil_a121, "p/1", some 0⟩, ⟨civil_a120, "", none⟩⟩,
  ⟨⟨civil_a122, "p/1", some 0⟩, ⟨civil_a121, "p/1", some 0⟩⟩,
  ⟨⟨civil_a128, "p/1", some 0⟩, ⟨civil_a127, "", none⟩⟩,
  ⟨⟨civil_a135, "p/2", some 1⟩, ⟨civil_a135, "p/1", some 0⟩⟩
]

theorem civil_refs_001_checked : civil_refs_001.all Ref.ok = true := by decide +kernel

theorem civil_refs_001_sound : ∀ r ∈ civil_refs_001, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_001_checked

def civil_refs_002 : List Ref := [
  ⟨⟨civil_a143, "p/1", some 0⟩, ⟨civil_a140, "", none⟩⟩,
  ⟨⟨civil_a143, "p/2", some 1⟩, ⟨civil_a142, "", none⟩⟩,
  ⟨⟨civil_a143, "p/2", some 1⟩, ⟨civil_a143, "p/1", some 0⟩⟩,
  ⟨⟨civil_a144, "p/2", some 1⟩, ⟨civil_a144, "p/1", some 0⟩⟩,
  ⟨⟨civil_a145, "p/1", some 0⟩, ⟨civil_a144, "", none⟩⟩,
  ⟨⟨civil_a154, "p/1", some 0⟩, ⟨civil_a148, "", none⟩⟩,
  ⟨⟨civil_a154, "p/1", some 0⟩, ⟨civil_a149, "", none⟩⟩,
  ⟨⟨civil_a165, "p/2", some 1⟩, ⟨civil_a165, "p/1", some 0⟩⟩,
  ⟨⟨civil_a170, "p/2", some 1⟩, ⟨civil_a170, "p/1", some 0⟩⟩,
  ⟨⟨civil_a178, "p/2", some 1⟩, ⟨civil_a178, "p/1", some 0⟩⟩,
  ⟨⟨civil_a191, "p/2", some 1⟩, ⟨civil_a191, "p/1", some 0⟩⟩,
  ⟨⟨civil_a192, "p/2", some 1⟩, ⟨civil_a204, "", none⟩⟩,
  ⟨⟨civil_a196, "p/2", some 1⟩, ⟨civil_a196, "p/1", some 0⟩⟩,
  ⟨⟨civil_a196, "p/2", some 1⟩, ⟨civil_a188, "p/2", some 1⟩⟩,
  ⟨⟨civil_a196, "p/2", some 1⟩, ⟨civil_a189, "", none⟩⟩,
  ⟨⟨civil_a196, "p/2", some 1⟩, ⟨civil_a190, "", none⟩⟩,
  ⟨⟨civil_a201, "p/3", some 2⟩, ⟨civil_a201, "p/2", some 1⟩⟩,
  ⟨⟨civil_a203, "p/3", some 2⟩, ⟨civil_a203, "p/2", some 1⟩⟩,
  ⟨⟨civil_a204, "p/2", some 1⟩, ⟨civil_a204, "p/1", some 0⟩⟩,
  ⟨⟨civil_a204, "p/3", some 2⟩, ⟨civil_a204, "p/1", some 0⟩⟩,
  ⟨⟨civil_a205, "p/2", some 1⟩, ⟨civil_a205, "p/1", some 0⟩⟩,
  ⟨⟨civil_a206, "p/2", some 1⟩, ⟨civil_a205, "p/3", some 2⟩⟩,
  ⟨⟨civil_a207, "p/1", some 0⟩, ⟨civil_a194, "", none⟩⟩,
  ⟨⟨civil_a216, "p/2", some 1⟩, ⟨civil_a216, "p/1", some 0⟩⟩,
  ⟨⟨civil_a217, "p/2", some 1⟩, ⟨civil_a217, "p/1", some 0⟩⟩,
  ⟨⟨civil_a218, "p/2", some 1⟩, ⟨civil_a218, "p/1", some 0⟩⟩,
  ⟨⟨civil_a219, "p/2", some 1⟩, ⟨civil_a219, "p/1", some 0⟩⟩,
  ⟨⟨civil_a220, "p/2", some 1⟩, ⟨civil_a220, "p/1", some 0⟩⟩,
  ⟨⟨civil_a226, "p/2", some 1⟩, ⟨civil_a226, "p/1", some 0⟩⟩,
  ⟨⟨civil_a227, "p/2", some 1⟩, ⟨civil_a227, "p/1", some 0⟩⟩,
  ⟨⟨civil_a231, "p/2", some 1⟩, ⟨civil_a231, "p/1", some 0⟩⟩,
  ⟨⟨civil_a232, "p/1", some 0⟩, ⟨civil_a231, "", none⟩⟩
]

theorem civil_refs_002_checked : civil_refs_002.all Ref.ok = true := by decide +kernel

theorem civil_refs_002_sound : ∀ r ∈ civil_refs_002, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_002_checked

def civil_refs_003 : List Ref := [
  ⟨⟨civil_a236, "p/2", some 1⟩, ⟨civil_a236, "p/1", some 0⟩⟩,
  ⟨⟨civil_a237, "p/2", some 1⟩, ⟨civil_a237, "p/1", some 0⟩⟩,
  ⟨⟨civil_a240, "p/2", some 1⟩, ⟨civil_a240, "p/1", some 0⟩⟩,
  ⟨⟨civil_a242, "p/2", some 1⟩, ⟨civil_a242, "p/1", some 0⟩⟩,
  ⟨⟨civil_a244, "p/2", some 1⟩, ⟨civil_a244, "p/1", some 0⟩⟩,
  ⟨⟨civil_a246, "p/2", some 1⟩, ⟨civil_a246, "p/1", some 0⟩⟩,
  ⟨⟨civil_a250, "p/1", some 0⟩, ⟨civil_a249, "", none⟩⟩,
  ⟨⟨civil_a255, "p/1", some 0⟩, ⟨civil_a252, "p/1", some 0⟩⟩,
  ⟨⟨civil_a255, "p/2", some 1⟩, ⟨civil_a255, "p/1", some 0⟩⟩,
  ⟨⟨civil_a258, "p/1", some 0⟩, ⟨civil_a257, "", none⟩⟩,
  ⟨⟨civil_a259, "p/2", some 1⟩, ⟨civil_a259, "p/1", some 0⟩⟩,
  ⟨⟨civil_a260, "p/2", some 1⟩, ⟨civil_a260, "p/1", some 0⟩⟩,
  ⟨⟨civil_a266, "p/2", some 1⟩, ⟨civil_a266, "p/1", some 0⟩⟩,
  ⟨⟨civil_a268, "p/2", some 1⟩, ⟨civil_a268, "p/1", some 0⟩⟩,
  ⟨⟨civil_a268, "p/3", some 2⟩, ⟨civil_a215, "", none⟩⟩,
  ⟨⟨civil_a268, "p/3", some 2⟩, ⟨civil_a239, "", none⟩⟩,
  ⟨⟨civil_a271, "p/2", some 1⟩, ⟨civil_a271, "p/1", some 0⟩⟩,
  ⟨⟨civil_a274, "p/2", some 1⟩, ⟨civil_a274, "p/1", some 0⟩⟩,
  ⟨⟨civil_a280, "p/2", some 4⟩, ⟨civil_a280, "p/1", some 0⟩⟩,
  ⟨⟨civil_a280, "p/2", some 4⟩, ⟨civil_a280, "p/1", some 0⟩⟩,
  ⟨⟨civil_a281, "p/1", some 0⟩, ⟨civil_a280, "", none⟩⟩,
  ⟨⟨civil_a281, "p/2", some 1⟩, ⟨civil_a280, "p/1/i/2", some 2⟩⟩,
  ⟨⟨civil_a283, "p/2", some 1⟩, ⟨civil_a283, "p/1", some 0⟩⟩,
  ⟨⟨civil_a284, "p/1", some 0⟩, ⟨civil_a280, "", none⟩⟩,
  ⟨⟨civil_a285, "p/2", some 1⟩, ⟨civil_a285, "p/1", some 0⟩⟩,
  ⟨⟨civil_a288, "p/1", some 0⟩, ⟨civil_a287, "", none⟩⟩,
  ⟨⟨civil_a289, "p/1", some 0⟩, ⟨civil_a280, "", none⟩⟩,
  ⟨⟨civil_a289, "p/1", some 0⟩, ⟨civil_a287, "", none⟩⟩,
  ⟨⟨civil_a289_2, "p/2", some 1⟩, ⟨civil_a289_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a290, "p/1", some 0⟩, ⟨civil_a213, "", none⟩⟩,
  ⟨⟨civil_a290, "p/1", some 0⟩, ⟨civil_a214, "", none⟩⟩,
  ⟨⟨civil_a290, "p/1", some 0⟩, ⟨civil_a216, "", none⟩⟩
]

theorem civil_refs_003_checked : civil_refs_003.all Ref.ok = true := by decide +kernel

theorem civil_refs_003_sound : ∀ r ∈ civil_refs_003, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_003_checked

def civil_refs_004 : List Ref := [
  ⟨⟨civil_a290, "p/1", some 0⟩, ⟨civil_a244, "", none⟩⟩,
  ⟨⟨civil_a290, "p/2", some 1⟩, ⟨civil_a280, "", none⟩⟩,
  ⟨⟨civil_a290, "p/2", some 1⟩, ⟨civil_a289, "", none⟩⟩,
  ⟨⟨civil_a290, "p/2", some 1⟩, ⟨civil_a289, "p/1", some 0⟩⟩,
  ⟨⟨civil_a290, "p/2", some 1⟩, ⟨civil_a289_2, "", none⟩⟩,
  ⟨⟨civil_a294, "p/1", some 0⟩, ⟨civil_a245, "", none⟩⟩,
  ⟨⟨civil_a299, "p/1", some 0⟩, ⟨civil_a298, "", none⟩⟩,
  ⟨⟨civil_a300, "p/2", some 1⟩, ⟨civil_a300, "p/1", some 0⟩⟩,
  ⟨⟨civil_a301, "p/1", some 0⟩, ⟨civil_a214, "", none⟩⟩,
  ⟨⟨civil_a304, "p/2", some 1⟩, ⟨civil_a304, "p/1", some 0⟩⟩,
  ⟨⟨civil_a305, "p/2", some 1⟩, ⟨civil_a305, "p/1", some 0⟩⟩,
  ⟨⟨civil_a310, "p/2", some 1⟩, ⟨civil_a310, "p/1", some 0⟩⟩,
  ⟨⟨civil_a311, "p/2", some 1⟩, ⟨civil_a311, "p/1", some 0⟩⟩,
  ⟨⟨civil_a314, "p/2", some 1⟩, ⟨civil_a314, "p/1", some 0⟩⟩,
  ⟨⟨civil_a315, "p/2", some 1⟩, ⟨civil_a315, "p/1", some 0⟩⟩,
  ⟨⟨civil_a316, "p/2", some 1⟩, ⟨civil_a316, "p/1", some 0⟩⟩,
  ⟨⟨civil_a319, "p/1", some 0⟩, ⟨civil_a213, "", none⟩⟩,
  ⟨⟨civil_a319, "p/1", some 0⟩, ⟨civil_a214, "", none⟩⟩,
  ⟨⟨civil_a319, "p/1", some 0⟩, ⟨civil_a216, "", none⟩⟩,
  ⟨⟨civil_a319, "p/1", some 0⟩, ⟨civil_a244, "", none⟩⟩,
  ⟨⟨civil_a320, "p/2", some 1⟩, ⟨civil_a320, "p/1", some 0⟩⟩,
  ⟨⟨civil_a335, "p/1", some 0⟩, ⟨civil_a334, "", none⟩⟩,
  ⟨⟨civil_a337, "p/1", some 0⟩, ⟨civil_a336, "", none⟩⟩,
  ⟨⟨civil_a337, "p/2", some 1⟩, ⟨civil_a337, "p/1", some 0⟩⟩,
  ⟨⟨civil_a340, "p/2", some 1⟩, ⟨civil_a340, "p/1", some 0⟩⟩,
  ⟨⟨civil_a343, "p/1", some 0⟩, ⟨civil_a249, "", none⟩⟩,
  ⟨⟨civil_a343, "p/1", some 0⟩, ⟨civil_a251, "", none⟩⟩,
  ⟨⟨civil_a343, "p/1", some 0⟩, ⟨civil_a321, "", none⟩⟩,
  ⟨⟨civil_a343, "p/1", some 0⟩, ⟨civil_a325, "", none⟩⟩,
  ⟨⟨civil_a349, "p/1", some 0⟩, ⟨civil_a450, "", none⟩⟩,
  ⟨⟨civil_a349, "p/2", some 1⟩, ⟨civil_a451, "", none⟩⟩,
  ⟨⟨civil_a349, "p/2", some 1⟩, ⟨civil_a349, "p/1", some 0⟩⟩
]

theorem civil_refs_004_checked : civil_refs_004.all Ref.ok = true := by decide +kernel

theorem civil_refs_004_sound : ∀ r ∈ civil_refs_004, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_004_checked

def civil_refs_005 : List Ref := [
  ⟨⟨civil_a353, "p/3", some 2⟩, ⟨civil_a353, "p/2", some 1⟩⟩,
  ⟨⟨civil_a354, "p/1", some 0⟩, ⟨civil_a353, "", none⟩⟩,
  ⟨⟨civil_a357, "p/2", some 1⟩, ⟨civil_a357, "p/1", some 0⟩⟩,
  ⟨⟨civil_a367, "p/1", some 0⟩, ⟨civil_a203, "p/1", some 0⟩⟩,
  ⟨⟨civil_a367, "p/1", some 0⟩, ⟨civil_a203, "p/2", some 1⟩⟩,
  ⟨⟨civil_a368, "p/2", some 1⟩, ⟨civil_a368, "p/1", some 0⟩⟩,
  ⟨⟨civil_a368, "p/2", some 1⟩, ⟨civil_a368, "p/1", some 0⟩⟩,
  ⟨⟨civil_a370, "p/1", some 0⟩, ⟨civil_a214, "", none⟩⟩,
  ⟨⟨civil_a370, "p/1", some 0⟩, ⟨civil_a321, "", none⟩⟩,
  ⟨⟨civil_a370, "p/1", some 0⟩, ⟨civil_a333, "", none⟩⟩,
  ⟨⟨civil_a370, "p/1", some 0⟩, ⟨civil_a340, "", none⟩⟩,
  ⟨⟨civil_a370, "p/1", some 0⟩, ⟨civil_a341, "", none⟩⟩,
  ⟨⟨civil_a370, "p/1", some 0⟩, ⟨civil_a342, "", none⟩⟩,
  ⟨⟨civil_a375, "p/2", some 1⟩, ⟨civil_a375, "p/1", some 0⟩⟩,
  ⟨⟨civil_a381, "p/2", some 1⟩, ⟨civil_a381, "p/1", some 0⟩⟩,
  ⟨⟨civil_a382, "p/2", some 1⟩, ⟨civil_a382, "p/1", some 0⟩⟩,
  ⟨⟨civil_a383, "p/2", some 1⟩, ⟨civil_a383, "p/1", some 0⟩⟩,
  ⟨⟨civil_a385, "p/2", some 1⟩, ⟨civil_a385, "p/1", some 0⟩⟩,
  ⟨⟨civil_a389, "p/2", some 1⟩, ⟨civil_a389, "p/1", some 0⟩⟩,
  ⟨⟨civil_a397, "p/2", some 1⟩, ⟨civil_a397, "p/1", some 0⟩⟩,
  ⟨⟨civil_a404, "p/2", some 1⟩, ⟨civil_a404, "p/1", some 0⟩⟩,
  ⟨⟨civil_a405, "p/1", some 0⟩, ⟨civil_a404, "p/1", some 0⟩⟩,
  ⟨⟨civil_a405, "p/2", some 1⟩, ⟨civil_a405, "p/1", some 0⟩⟩,
  ⟨⟨civil_a406, "p/2", some 1⟩, ⟨civil_a406, "p/1", some 0⟩⟩,
  ⟨⟨civil_a407, "p/1", some 0⟩, ⟨civil_a406, "", none⟩⟩,
  ⟨⟨civil_a410, "p/1", some 0⟩, ⟨civil_a409, "", none⟩⟩,
  ⟨⟨civil_a411, "p/1", some 0⟩, ⟨civil_a413, "", none⟩⟩,
  ⟨⟨civil_a411, "p/1", some 0⟩, ⟨civil_a415, "", none⟩⟩,
  ⟨⟨civil_a411, "p/1", some 0⟩, ⟨civil_a422, "", none⟩⟩,
  ⟨⟨civil_a411, "p/1", some 0⟩, ⟨civil_a424, "", none⟩⟩,
  ⟨⟨civil_a411, "p/1", some 0⟩, ⟨civil_a427, "", none⟩⟩,
  ⟨⟨civil_a411, "p/1", some 0⟩, ⟨civil_a410, "", none⟩⟩
]

theorem civil_refs_005_checked : civil_refs_005.all Ref.ok = true := by decide +kernel

theorem civil_refs_005_sound : ∀ r ∈ civil_refs_005, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_005_checked

def civil_refs_006 : List Ref := [
  ⟨⟨civil_a425, "p/2", some 1⟩, ⟨civil_a425, "p/1", some 0⟩⟩,
  ⟨⟨civil_a427, "p/2", some 1⟩, ⟨civil_a427, "p/1", some 0⟩⟩,
  ⟨⟨civil_a428_2, "p/2", some 1⟩, ⟨civil_a428_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a428_2, "p/3", some 2⟩, ⟨civil_a428_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a428_2, "p/3", some 2⟩, ⟨civil_a428_2, "p/2", some 1⟩⟩,
  ⟨⟨civil_a428_3, "p/2", some 1⟩, ⟨civil_a428_3, "p/1", some 0⟩⟩,
  ⟨⟨civil_a428_3, "p/2", some 1⟩, ⟨civil_a428_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a436_2, "p/4", some 6⟩, ⟨civil_a436_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a436_2, "p/4", some 6⟩, ⟨civil_a436_2, "p/3", some 5⟩⟩,
  ⟨⟨civil_a438, "p/1", some 0⟩, ⟨civil_a437, "", none⟩⟩,
  ⟨⟨civil_a439, "p/1", some 0⟩, ⟨civil_a408, "", none⟩⟩,
  ⟨⟨civil_a441, "p/2", some 1⟩, ⟨civil_a425, "p/2", some 1⟩⟩,
  ⟨⟨civil_a441, "p/2", some 1⟩, ⟨civil_a441, "p/1", some 0⟩⟩,
  ⟨⟨civil_a442, "p/2", some 5⟩, ⟨civil_a442, "p/1/i/4", some 4⟩⟩,
  ⟨⟨civil_a443, "p/1", some 0⟩, ⟨civil_a442, "", none⟩⟩,
  ⟨⟨civil_a444, "p/3", some 2⟩, ⟨civil_a444, "p/2", some 1⟩⟩,
  ⟨⟨civil_a448, "p/1", some 0⟩, ⟨civil_a444, "", none⟩⟩,
  ⟨⟨civil_a448, "p/2", some 1⟩, ⟨civil_a425, "", none⟩⟩,
  ⟨⟨civil_a448, "p/2", some 1⟩, ⟨civil_a427, "", none⟩⟩,
  ⟨⟨civil_a450, "p/2", some 1⟩, ⟨civil_a450, "p/1", some 0⟩⟩,
  ⟨⟨civil_a451, "p/1", some 0⟩, ⟨civil_a450, "", none⟩⟩,
  ⟨⟨civil_a452, "p/2", some 1⟩, ⟨civil_a452, "p/1", some 0⟩⟩,
  ⟨⟨civil_a455, "p/1", some 0⟩, ⟨civil_a454, "", none⟩⟩,
  ⟨⟨civil_a465, "p/2", some 1⟩, ⟨civil_a465, "p/1", some 0⟩⟩,
  ⟨⟨civil_a467, "p/2", some 1⟩, ⟨civil_a467, "p/1", some 0⟩⟩,
  ⟨⟨civil_a476, "p/2", some 1⟩, ⟨civil_a476, "p/1", some 0⟩⟩,
  ⟨⟨civil_a479, "p/2", some 1⟩, ⟨civil_a479, "p/1", some 0⟩⟩,
  ⟨⟨civil_a479, "p/2", some 1⟩, ⟨civil_a477, "", none⟩⟩,
  ⟨⟨civil_a480, "p/2", some 1⟩, ⟨civil_a480, "p/1", some 0⟩⟩,
  ⟨⟨civil_a480, "p/2", some 1⟩, ⟨civil_a450, "", none⟩⟩,
  ⟨⟨civil_a480, "p/2", some 1⟩, ⟨civil_a452, "", none⟩⟩,
  ⟨⟨civil_a482, "p/2", some 1⟩, ⟨civil_a482, "p/1", some 0⟩⟩
]

theorem civil_refs_006_checked : civil_refs_006.all Ref.ok = true := by decide +kernel

theorem civil_refs_006_sound : ∀ r ∈ civil_refs_006, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_006_checked

def civil_refs_007 : List Ref := [
  ⟨⟨civil_a482, "p/2/i/5", some 6⟩, ⟨civil_a482, "p/2/i/1", some 2⟩⟩,
  ⟨⟨civil_a483, "p/2", some 1⟩, ⟨civil_a483, "p/1", some 0⟩⟩,
  ⟨⟨civil_a485, "p/1", some 0⟩, ⟨civil_a481, "", none⟩⟩,
  ⟨⟨civil_a489, "p/2", some 1⟩, ⟨civil_a489, "p/1", some 0⟩⟩,
  ⟨⟨civil_a492, "p/2", some 1⟩, ⟨civil_a492, "p/1", some 0⟩⟩,
  ⟨⟨civil_a499, "p/1", some 0⟩, ⟨civil_a476, "", none⟩⟩,
  ⟨⟨civil_a499, "p/1", some 0⟩, ⟨civil_a479, "", none⟩⟩,
  ⟨⟨civil_a503, "p/1", some 0⟩, ⟨civil_a451, "p/1", some 0⟩⟩,
  ⟨⟨civil_a511, "p/1", some 0⟩, ⟨civil_a510, "p/2", some 1⟩⟩,
  ⟨⟨civil_a524, "p/1", some 0⟩, ⟨civil_a514, "", none⟩⟩,
  ⟨⟨civil_a524, "p/1", some 0⟩, ⟨civil_a522, "", none⟩⟩,
  ⟨⟨civil_a526, "p/1", some 0⟩, ⟨civil_a516, "", none⟩⟩,
  ⟨⟨civil_a526, "p/1", some 0⟩, ⟨civil_a517, "", none⟩⟩,
  ⟨⟨civil_a526, "p/1", some 0⟩, ⟨civil_a520, "", none⟩⟩,
  ⟨⟨civil_a528, "p/2", some 1⟩, ⟨civil_a528, "p/1", some 0⟩⟩,
  ⟨⟨civil_a528, "p/3", some 2⟩, ⟨civil_a528, "p/2", some 1⟩⟩,
  ⟨⟨civil_a535, "p/2", some 1⟩, ⟨civil_a535, "p/1", some 0⟩⟩,
  ⟨⟨civil_a536, "p/2", some 1⟩, ⟨civil_a536, "p/1", some 0⟩⟩,
  ⟨⟨civil_a538, "p/2", some 1⟩, ⟨civil_a538, "p/1", some 0⟩⟩,
  ⟨⟨civil_a539, "p/2", some 1⟩, ⟨civil_a539, "p/1", some 0⟩⟩,
  ⟨⟨civil_a540, "p/1", some 0⟩, ⟨civil_a539, "", none⟩⟩,
  ⟨⟨civil_a541, "p/1", some 0⟩, ⟨civil_a539, "", none⟩⟩,
  ⟨⟨civil_a542, "p/1", some 0⟩, ⟨civil_a539, "", none⟩⟩,
  ⟨⟨civil_a543, "p/2", some 1⟩, ⟨civil_a543, "p/1", some 0⟩⟩,
  ⟨⟨civil_a545, "p/1", some 0⟩, ⟨civil_a544, "", none⟩⟩,
  ⟨⟨civil_a547, "p/2", some 1⟩, ⟨civil_a547, "p/1", some 0⟩⟩,
  ⟨⟨civil_a548, "p/2", some 1⟩, ⟨civil_a548, "p/1", some 0⟩⟩,
  ⟨⟨civil_a549, "p/1", some 0⟩, ⟨civil_a536, "", none⟩⟩,
  ⟨⟨civil_a549, "p/1", some 0⟩, ⟨civil_a548, "", none⟩⟩,
  ⟨⟨civil_a552, "p/2", some 1⟩, ⟨civil_a552, "p/1", some 0⟩⟩,
  ⟨⟨civil_a556, "p/2", some 3⟩, ⟨civil_a556, "p/1", some 0⟩⟩,
  ⟨⟨civil_a564, "p/2", some 1⟩, ⟨civil_a564, "p/1", some 0⟩⟩
]

theorem civil_refs_007_checked : civil_refs_007.all Ref.ok = true := by decide +kernel

theorem civil_refs_007_sound : ∀ r ∈ civil_refs_007, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_007_checked

def civil_refs_008 : List Ref := [
  ⟨⟨civil_a564, "p/3", some 2⟩, ⟨civil_a564, "p/2", some 1⟩⟩,
  ⟨⟨civil_a565, "p/2", some 1⟩, ⟨civil_a551, "", none⟩⟩,
  ⟨⟨civil_a565, "p/2", some 1⟩, ⟨civil_a565, "p/1", some 0⟩⟩,
  ⟨⟨civil_a568, "p/2", some 1⟩, ⟨civil_a568, "p/1", some 0⟩⟩,
  ⟨⟨civil_a570, "p/1", some 0⟩, ⟨civil_a569, "", none⟩⟩,
  ⟨⟨civil_a571, "p/2", some 1⟩, ⟨civil_a571, "p/1", some 0⟩⟩,
  ⟨⟨civil_a572, "p/2", some 1⟩, ⟨civil_a572, "p/1", some 0⟩⟩,
  ⟨⟨civil_a573, "p/1", some 0⟩, ⟨civil_a572, "", none⟩⟩,
  ⟨⟨civil_a575, "p/2", some 1⟩, ⟨civil_a575, "p/1", some 0⟩⟩,
  ⟨⟨civil_a576, "p/2", some 1⟩, ⟨civil_a576, "p/1", some 0⟩⟩,
  ⟨⟨civil_a577, "p/1", some 0⟩, ⟨civil_a576, "", none⟩⟩,
  ⟨⟨civil_a578, "p/2", some 1⟩, ⟨civil_a578, "p/1", some 0⟩⟩,
  ⟨⟨civil_a580, "p/1", some 0⟩, ⟨civil_a575, "p/1", some 0⟩⟩,
  ⟨⟨civil_a580, "p/2", some 1⟩, ⟨civil_a580, "p/1", some 0⟩⟩,
  ⟨⟨civil_a581, "p/1", some 0⟩, ⟨civil_a580, "", none⟩⟩,
  ⟨⟨civil_a581, "p/2", some 1⟩, ⟨civil_a581, "p/1", some 0⟩⟩,
  ⟨⟨civil_a583, "p/1", some 0⟩, ⟨civil_a536, "", none⟩⟩,
  ⟨⟨civil_a583, "p/1", some 0⟩, ⟨civil_a572, "", none⟩⟩,
  ⟨⟨civil_a583, "p/1", some 0⟩, ⟨civil_a575, "", none⟩⟩,
  ⟨⟨civil_a583, "p/1", some 0⟩, ⟨civil_a580, "", none⟩⟩,
  ⟨⟨civil_a583, "p/1", some 0⟩, ⟨civil_a581, "", none⟩⟩,
  ⟨⟨civil_a589, "p/1", some 0⟩, ⟨civil_a588, "", none⟩⟩,
  ⟨⟨civil_a590, "p/2", some 1⟩, ⟨civil_a590, "p/1", some 0⟩⟩,
  ⟨⟨civil_a594, "p/2", some 1⟩, ⟨civil_a203, "", none⟩⟩,
  ⟨⟨civil_a597, "p/1", some 0⟩, ⟨civil_a596, "", none⟩⟩,
  ⟨⟨civil_a602, "p/1", some 0⟩, ⟨civil_a580, "", none⟩⟩,
  ⟨⟨civil_a602, "p/1", some 0⟩, ⟨civil_a582, "", none⟩⟩,
  ⟨⟨civil_a602, "p/2", some 1⟩, ⟨civil_a602, "p/1", some 0⟩⟩,
  ⟨⟨civil_a604, "p/1", some 0⟩, ⟨civil_a376, "", none⟩⟩,
  ⟨⟨civil_a604, "p/1", some 0⟩, ⟨civil_a377, "p/2", some 1⟩⟩,
  ⟨⟨civil_a611, "p/2", some 1⟩, ⟨civil_a594, "p/2", some 1⟩⟩,
  ⟨⟨civil_a612, "p/1", some 0⟩, ⟨civil_a559, "", none⟩⟩
]

theorem civil_refs_008_checked : civil_refs_008.all Ref.ok = true := by decide +kernel

theorem civil_refs_008_sound : ∀ r ∈ civil_refs_008, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_008_checked

def civil_refs_009 : List Ref := [
  ⟨⟨civil_a612, "p/1", some 0⟩, ⟨civil_a601, "", none⟩⟩,
  ⟨⟨civil_a620, "p/1", some 0⟩, ⟨civil_a619, "", none⟩⟩,
  ⟨⟨civil_a622, "p/2", some 1⟩, ⟨civil_a622, "p/1", some 0⟩⟩,
  ⟨⟨civil_a627, "p/2", some 1⟩, ⟨civil_a627, "p/1", some 0⟩⟩,
  ⟨⟨civil_a629, "p/2", some 1⟩, ⟨civil_a629, "p/1", some 0⟩⟩,
  ⟨⟨civil_a630, "p/2", some 1⟩, ⟨civil_a630, "p/1", some 0⟩⟩,
  ⟨⟨civil_a635, "p/2", some 1⟩, ⟨civil_a635, "p/1", some 0⟩⟩,
  ⟨⟨civil_a636, "p/1", some 0⟩, ⟨civil_a635, "", none⟩⟩,
  ⟨⟨civil_a637, "p/1", some 0⟩, ⟨civil_a635, "", none⟩⟩,
  ⟨⟨civil_a637, "p/2", some 1⟩, ⟨civil_a637, "p/1", some 0⟩⟩,
  ⟨⟨civil_a638, "p/2", some 1⟩, ⟨civil_a638, "p/1", some 0⟩⟩,
  ⟨⟨civil_a638, "p/2", some 1⟩, ⟨civil_a635, "p/2", some 1⟩⟩,
  ⟨⟨civil_a639, "p/1", some 0⟩, ⟨civil_a635, "", none⟩⟩,
  ⟨⟨civil_a639, "p/2", some 1⟩, ⟨civil_a639, "p/1", some 0⟩⟩,
  ⟨⟨civil_a641, "p/1", some 0⟩, ⟨civil_a640, "", none⟩⟩,
  ⟨⟨civil_a642, "p/1", some 0⟩, ⟨civil_a641, "", none⟩⟩,
  ⟨⟨civil_a642, "p/1", some 0⟩, ⟨civil_a288, "", none⟩⟩,
  ⟨⟨civil_a643, "p/1", some 0⟩, ⟨civil_a283, "", none⟩⟩,
  ⟨⟨civil_a644, "p/2", some 1⟩, ⟨civil_a644, "p/1", some 0⟩⟩,
  ⟨⟨civil_a644, "p/2", some 1⟩, ⟨civil_a283, "p/2", some 1⟩⟩,
  ⟨⟨civil_a645, "p/1", some 0⟩, ⟨civil_a644, "", none⟩⟩,
  ⟨⟨civil_a646, "p/2", some 1⟩, ⟨civil_a646, "p/1", some 0⟩⟩,
  ⟨⟨civil_a647, "p/2", some 1⟩, ⟨civil_a647, "p/1", some 0⟩⟩,
  ⟨⟨civil_a652, "p/1", some 0⟩, ⟨civil_a627, "", none⟩⟩,
  ⟨⟨civil_a652, "p/1", some 0⟩, ⟨civil_a628, "", none⟩⟩,
  ⟨⟨civil_a652, "p/1", some 0⟩, ⟨civil_a631, "", none⟩⟩,
  ⟨⟨civil_a652, "p/1", some 0⟩, ⟨civil_a635, "", none⟩⟩,
  ⟨⟨civil_a652, "p/1", some 0⟩, ⟨civil_a638, "", none⟩⟩,
  ⟨⟨civil_a652, "p/1", some 0⟩, ⟨civil_a640, "", none⟩⟩,
  ⟨⟨civil_a652, "p/1", some 0⟩, ⟨civil_a641, "", none⟩⟩,
  ⟨⟨civil_a652, "p/1", some 0⟩, ⟨civil_a643, "", none⟩⟩,
  ⟨⟨civil_a652, "p/1", some 0⟩, ⟨civil_a647, "", none⟩⟩
]

theorem civil_refs_009_checked : civil_refs_009.all Ref.ok = true := by decide +kernel

theorem civil_refs_009_sound : ∀ r ∈ civil_refs_009, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_009_checked

def civil_refs_010 : List Ref := [
  ⟨⟨civil_a653, "p/1", some 0⟩, ⟨civil_a628, "", none⟩⟩,
  ⟨⟨civil_a653, "p/1", some 0⟩, ⟨civil_a638, "", none⟩⟩,
  ⟨⟨civil_a653, "p/1", some 0⟩, ⟨civil_a640, "", none⟩⟩,
  ⟨⟨civil_a653, "p/1", some 0⟩, ⟨civil_a646, "", none⟩⟩,
  ⟨⟨civil_a653, "p/1", some 0⟩, ⟨civil_a648, "", none⟩⟩,
  ⟨⟨civil_a653, "p/1", some 0⟩, ⟨civil_a650, "", none⟩⟩,
  ⟨⟨civil_a653, "p/1", some 0⟩, ⟨civil_a652, "", none⟩⟩,
  ⟨⟨civil_a654, "p/1", some 0⟩, ⟨civil_a610, "p/1", some 0⟩⟩,
  ⟨⟨civil_a654, "p/1", some 0⟩, ⟨civil_a615, "", none⟩⟩,
  ⟨⟨civil_a654, "p/1", some 0⟩, ⟨civil_a617, "", none⟩⟩,
  ⟨⟨civil_a659, "p/2", some 1⟩, ⟨civil_a659, "p/1", some 0⟩⟩,
  ⟨⟨civil_a660, "p/2", some 1⟩, ⟨civil_a660, "p/1", some 0⟩⟩,
  ⟨⟨civil_a662, "p/1", some 0⟩, ⟨civil_a660, "", none⟩⟩,
  ⟨⟨civil_a662, "p/2", some 1⟩, ⟨civil_a662, "p/1", some 0⟩⟩,
  ⟨⟨civil_a663, "p/2", some 1⟩, ⟨civil_a663, "p/1", some 0⟩⟩,
  ⟨⟨civil_a665, "p/2", some 1⟩, ⟨civil_a665, "p/1", some 0⟩⟩,
  ⟨⟨civil_a665, "p/2", some 1⟩, ⟨civil_a656, "p/2", some 1⟩⟩,
  ⟨⟨civil_a666, "p/1", some 0⟩, ⟨civil_a665, "", none⟩⟩,
  ⟨⟨civil_a667, "p/3", some 2⟩, ⟨civil_a667, "p/2", some 1⟩⟩,
  ⟨⟨civil_a667, "p/3", some 2⟩, ⟨civil_a536, "", none⟩⟩,
  ⟨⟨civil_a670, "p/2", some 1⟩, ⟨civil_a670, "p/1", some 0⟩⟩,
  ⟨⟨civil_a671, "p/2", some 1⟩, ⟨civil_a671, "p/1", some 0⟩⟩,
  ⟨⟨civil_a671, "p/2", some 1⟩, ⟨civil_a667, "", none⟩⟩,
  ⟨⟨civil_a672, "p/1", some 0⟩, ⟨civil_a667, "", none⟩⟩,
  ⟨⟨civil_a672, "p/1", some 0⟩, ⟨civil_a668, "", none⟩⟩,
  ⟨⟨civil_a674, "p/2", some 1⟩, ⟨civil_a674, "p/1", some 0⟩⟩,
  ⟨⟨civil_a674_4, "p/2", some 1⟩, ⟨civil_a674_4, "p/1", some 0⟩⟩,
  ⟨⟨civil_a674_4, "p/3", some 2⟩, ⟨civil_a674_4, "p/1", some 0⟩⟩,
  ⟨⟨civil_a674_6, "p/2", some 1⟩, ⟨civil_a674_6, "p/1", some 0⟩⟩,
  ⟨⟨civil_a674_8, "p/1", some 0⟩, ⟨civil_a674_6, "", none⟩⟩,
  ⟨⟨civil_a674_8, "p/1", some 0⟩, ⟨civil_a674_7, "", none⟩⟩,
  ⟨⟨civil_a674_9, "p/1", some 0⟩, ⟨civil_a674_3, "", none⟩⟩
]

theorem civil_refs_010_checked : civil_refs_010.all Ref.ok = true := by decide +kernel

theorem civil_refs_010_sound : ∀ r ∈ civil_refs_010, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_010_checked

def civil_refs_011 : List Ref := [
  ⟨⟨civil_a674_9, "p/1", some 0⟩, ⟨civil_a674_4, "", none⟩⟩,
  ⟨⟨civil_a674_9, "p/1", some 0⟩, ⟨civil_a674_6, "", none⟩⟩,
  ⟨⟨civil_a674_9, "p/1", some 0⟩, ⟨civil_a674_8, "", none⟩⟩,
  ⟨⟨civil_a677, "p/1", some 0⟩, ⟨civil_a676, "", none⟩⟩,
  ⟨⟨civil_a678, "p/2", some 1⟩, ⟨civil_a678, "p/1", some 0⟩⟩,
  ⟨⟨civil_a678, "p/5", some 4⟩, ⟨civil_a676, "p/2", some 1⟩⟩,
  ⟨⟨civil_a682, "p/2", some 1⟩, ⟨civil_a682, "p/1", some 0⟩⟩,
  ⟨⟨civil_a682, "p/2", some 1⟩, ⟨civil_a121, "", none⟩⟩,
  ⟨⟨civil_a682, "p/2", some 1⟩, ⟨civil_a123, "", none⟩⟩,
  ⟨⟨civil_a701, "p/1", some 0⟩, ⟨civil_a682, "", none⟩⟩,
  ⟨⟨civil_a701, "p/1", some 0⟩, ⟨civil_a684, "", none⟩⟩,
  ⟨⟨civil_a701, "p/1", some 0⟩, ⟨civil_a687, "", none⟩⟩,
  ⟨⟨civil_a701, "p/1", some 0⟩, ⟨civil_a688, "p/1", some 0⟩⟩,
  ⟨⟨civil_a701, "p/1", some 0⟩, ⟨civil_a688, "p/2", some 1⟩⟩,
  ⟨⟨civil_a703, "p/2", some 1⟩, ⟨civil_a703, "p/1", some 0⟩⟩,
  ⟨⟨civil_a706, "p/3", some 2⟩, ⟨civil_a706, "p/2", some 1⟩⟩,
  ⟨⟨civil_a707, "p/1", some 0⟩, ⟨civil_a681, "", none⟩⟩,
  ⟨⟨civil_a707, "p/1", some 0⟩, ⟨civil_a688, "", none⟩⟩,
  ⟨⟨civil_a717, "p/1", some 0⟩, ⟨civil_a716, "", none⟩⟩,
  ⟨⟨civil_a718, "p/2", some 1⟩, ⟨civil_a718, "p/1", some 0⟩⟩,
  ⟨⟨civil_a721, "p/2", some 1⟩, ⟨civil_a721, "p/1", some 0⟩⟩,
  ⟨⟨civil_a722, "p/1", some 0⟩, ⟨civil_a706, "p/2", some 1⟩⟩,
  ⟨⟨civil_a723, "p/1", some 0⟩, ⟨civil_a708, "", none⟩⟩,
  ⟨⟨civil_a724, "p/1", some 0⟩, ⟨civil_a87, "", none⟩⟩,
  ⟨⟨civil_a727, "p/2", some 1⟩, ⟨civil_a727, "p/1", some 0⟩⟩,
  ⟨⟨civil_a728, "p/1", some 0⟩, ⟨civil_a536, "", none⟩⟩,
  ⟨⟨civil_a728, "p/1", some 0⟩, ⟨civil_a727, "", none⟩⟩,
  ⟨⟨civil_a729, "p/2", some 1⟩, ⟨civil_a729, "p/1", some 0⟩⟩,
  ⟨⟨civil_a729, "p/2", some 1⟩, ⟨civil_a727, "", none⟩⟩,
  ⟨⟨civil_a738, "p/1", some 0⟩, ⟨civil_a683, "", none⟩⟩,
  ⟨⟨civil_a738, "p/1", some 0⟩, ⟨civil_a685, "", none⟩⟩,
  ⟨⟨civil_a739, "p/2", some 1⟩, ⟨civil_a688, "p/2", some 1⟩⟩
]

theorem civil_refs_011_checked : civil_refs_011.all Ref.ok = true := by decide +kernel

theorem civil_refs_011_sound : ∀ r ∈ civil_refs_011, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_011_checked

def civil_refs_012 : List Ref := [
  ⟨⟨civil_a745, "p/2", some 1⟩, ⟨civil_a745, "p/1", some 0⟩⟩,
  ⟨⟨civil_a747, "p/2", some 1⟩, ⟨civil_a747, "p/1", some 0⟩⟩,
  ⟨⟨civil_a748, "p/1", some 0⟩, ⟨civil_a747, "", none⟩⟩,
  ⟨⟨civil_a751, "p/2", some 1⟩, ⟨civil_a751, "p/1", some 0⟩⟩,
  ⟨⟨civil_a755, "p/1", some 0⟩, ⟨civil_a753, "", none⟩⟩,
  ⟨⟨civil_a755, "p/1", some 0⟩, ⟨civil_a754, "", none⟩⟩,
  ⟨⟨civil_a755, "p/2", some 1⟩, ⟨civil_a753, "", none⟩⟩,
  ⟨⟨civil_a755, "p/2", some 1⟩, ⟨civil_a754, "", none⟩⟩,
  ⟨⟨civil_a755, "p/2", some 1⟩, ⟨civil_a754, "p/1", some 0⟩⟩,
  ⟨⟨civil_a756, "p/2", some 1⟩, ⟨civil_a756, "p/1", some 0⟩⟩,
  ⟨⟨civil_a758, "p/2", some 1⟩, ⟨civil_a758, "p/1", some 0⟩⟩,
  ⟨⟨civil_a759, "p/2", some 1⟩, ⟨civil_a759, "p/1", some 0⟩⟩,
  ⟨⟨civil_a760, "p/2", some 1⟩, ⟨civil_a760, "p/1", some 0⟩⟩,
  ⟨⟨civil_a761, "p/2", some 1⟩, ⟨civil_a761, "p/1", some 0⟩⟩,
  ⟨⟨civil_a763, "p/1", some 0⟩, ⟨civil_a393, "", none⟩⟩,
  ⟨⟨civil_a763, "p/1", some 0⟩, ⟨civil_a394, "", none⟩⟩,
  ⟨⟨civil_a763, "p/1", some 0⟩, ⟨civil_a396, "", none⟩⟩,
  ⟨⟨civil_a763, "p/1", some 0⟩, ⟨civil_a399, "", none⟩⟩,
  ⟨⟨civil_a765, "p/2", some 1⟩, ⟨civil_a765, "p/1", some 0⟩⟩,
  ⟨⟨civil_a766, "p/2", some 1⟩, ⟨civil_a766, "p/1", some 0⟩⟩,
  ⟨⟨civil_a772, "p/2", some 1⟩, ⟨civil_a772, "p/1", some 0⟩⟩,
  ⟨⟨civil_a775, "p/2", some 1⟩, ⟨civil_a775, "p/1", some 0⟩⟩,
  ⟨⟨civil_a779, "p/2", some 3⟩, ⟨civil_a779, "p/1/i/2", some 2⟩⟩,
  ⟨⟨civil_a781, "p/6", some 5⟩, ⟨civil_a777, "", none⟩⟩,
  ⟨⟨civil_a801, "p/1", some 0⟩, ⟨civil_a808, "", none⟩⟩,
  ⟨⟨civil_a802, "p/1", some 0⟩, ⟨civil_a808, "", none⟩⟩,
  ⟨⟨civil_a806, "p/2", some 1⟩, ⟨civil_a806, "p/1", some 0⟩⟩,
  ⟨⟨civil_a812, "p/2", some 1⟩, ⟨civil_a812, "p/1", some 0⟩⟩,
  ⟨⟨civil_a813, "p/1", some 0⟩, ⟨civil_a807, "", none⟩⟩,
  ⟨⟨civil_a813, "p/1", some 0⟩, ⟨civil_a810, "", none⟩⟩,
  ⟨⟨civil_a813, "p/1", some 0⟩, ⟨civil_a812, "p/2", some 1⟩⟩,
  ⟨⟨civil_a814, "p/2", some 1⟩, ⟨civil_a814, "p/1", some 0⟩⟩
]

theorem civil_refs_012_checked : civil_refs_012.all Ref.ok = true := by decide +kernel

theorem civil_refs_012_sound : ∀ r ∈ civil_refs_012, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_012_checked

def civil_refs_013 : List Ref := [
  ⟨⟨civil_a815, "p/1/i/2", some 2⟩, ⟨civil_a809, "p/1", some 0⟩⟩,
  ⟨⟨civil_a816, "p/1/i/1", some 1⟩, ⟨civil_a807, "", none⟩⟩,
  ⟨⟨civil_a816, "p/1/i/1", some 1⟩, ⟨civil_a809, "", none⟩⟩,
  ⟨⟨civil_a816, "p/1/i/1", some 1⟩, ⟨civil_a815, "", none⟩⟩,
  ⟨⟨civil_a816, "p/1/i/1", some 1⟩, ⟨civil_a817, "", none⟩⟩,
  ⟨⟨civil_a816, "p/1/i/1", some 1⟩, ⟨civil_a820, "", none⟩⟩,
  ⟨⟨civil_a816, "p/1/i/1", some 1⟩, ⟨civil_a810, "", none⟩⟩,
  ⟨⟨civil_a817, "p/1", some 0⟩, ⟨civil_a807, "", none⟩⟩,
  ⟨⟨civil_a817, "p/1", some 0⟩, ⟨civil_a808, "", none⟩⟩,
  ⟨⟨civil_a817, "p/1", some 0⟩, ⟨civil_a809, "", none⟩⟩,
  ⟨⟨civil_a818, "p/1", some 0⟩, ⟨civil_a810, "", none⟩⟩,
  ⟨⟨civil_a819, "p/1", some 0⟩, ⟨civil_a808, "", none⟩⟩,
  ⟨⟨civil_a820, "p/1", some 0⟩, ⟨civil_a809, "", none⟩⟩,
  ⟨⟨civil_a822, "p/1", some 0⟩, ⟨civil_a816, "p/1/i/2", some 2⟩⟩,
  ⟨⟨civil_a824_2, "p/1", some 0⟩, ⟨civil_a837, "", none⟩⟩,
  ⟨⟨civil_a824_2, "p/1", some 0⟩, ⟨civil_a837_2, "", none⟩⟩,
  ⟨⟨civil_a825, "p/1", some 0⟩, ⟨civil_a806, "", none⟩⟩,
  ⟨⟨civil_a827, "p/2", some 1⟩, ⟨civil_a827, "p/1", some 0⟩⟩,
  ⟨⟨civil_a829, "p/3", some 2⟩, ⟨civil_a829, "p/2", some 1⟩⟩,
  ⟨⟨civil_a829, "p/5", some 4⟩, ⟨civil_a829, "p/2", some 1⟩⟩,
  ⟨⟨civil_a829, "p/5", some 4⟩, ⟨civil_a829, "p/3", some 2⟩⟩,
  ⟨⟨civil_a835, "p/1", some 0⟩, ⟨civil_a808, "p/2", some 1⟩⟩,
  ⟨⟨civil_a836, "p/2", some 1⟩, ⟨civil_a836, "p/1", some 0⟩⟩,
  ⟨⟨civil_a836_2, "p/2", some 1⟩, ⟨civil_a836_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a836_2, "p/2/i/2", some 3⟩, ⟨civil_a836_2, "p/2/i/1", some 2⟩⟩,
  ⟨⟨civil_a836_2, "p/3", some 4⟩, ⟨civil_a836_2, "p/2", some 1⟩⟩,
  ⟨⟨civil_a836_2, "p/4", some 5⟩, ⟨civil_a837, "", none⟩⟩,
  ⟨⟨civil_a836_2, "p/4", some 5⟩, ⟨civil_a909, "p/4", some 3⟩⟩,
  ⟨⟨civil_a836_2, "p/4", some 5⟩, ⟨civil_a837, "", none⟩⟩,
  ⟨⟨civil_a836_2, "p/4", some 5⟩, ⟨civil_a909, "p/4", some 3⟩⟩,
  ⟨⟨civil_a837, "p/2", some 1⟩, ⟨civil_a837, "p/1", some 0⟩⟩,
  ⟨⟨civil_a837, "p/3", some 5⟩, ⟨civil_a837, "p/1", some 0⟩⟩
]

theorem civil_refs_013_checked : civil_refs_013.all Ref.ok = true := by decide +kernel

theorem civil_refs_013_sound : ∀ r ∈ civil_refs_013, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_013_checked

def civil_refs_014 : List Ref := [
  ⟨⟨civil_a837, "p/4", some 6⟩, ⟨civil_a837, "p/3", some 5⟩⟩,
  ⟨⟨civil_a837, "p/6", some 8⟩, ⟨civil_a837, "p/3", some 5⟩⟩,
  ⟨⟨civil_a837, "p/6", some 8⟩, ⟨civil_a837, "p/5", some 7⟩⟩,
  ⟨⟨civil_a839, "p/1", some 0⟩, ⟨civil_a823, "", none⟩⟩,
  ⟨⟨civil_a839_2, "p/2", some 1⟩, ⟨civil_a839_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a839_2, "p/3", some 2⟩, ⟨civil_a839_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a839_3, "p/1", some 0⟩, ⟨civil_a406, "p/1", some 0⟩⟩,
  ⟨⟨civil_a839_3, "p/2", some 1⟩, ⟨civil_a839_3, "p/1", some 0⟩⟩,
  ⟨⟨civil_a839_3, "p/2", some 1⟩, ⟨civil_a406, "p/2", some 1⟩⟩,
  ⟨⟨civil_a841, "p/1", some 0⟩, ⟨civil_a840, "p/1/i/1", some 1⟩⟩,
  ⟨⟨civil_a842, "p/1", some 0⟩, ⟨civil_a840, "p/1/i/6", some 6⟩⟩,
  ⟨⟨civil_a843, "p/1", some 0⟩, ⟨civil_a806, "", none⟩⟩,
  ⟨⟨civil_a843, "p/1", some 0⟩, ⟨civil_a837, "", none⟩⟩,
  ⟨⟨civil_a843, "p/1", some 0⟩, ⟨civil_a837_2, "", none⟩⟩,
  ⟨⟨civil_a843, "p/1", some 0⟩, ⟨civil_a839_2, "", none⟩⟩,
  ⟨⟨civil_a843, "p/1", some 0⟩, ⟨civil_a839_3, "", none⟩⟩,
  ⟨⟨civil_a845, "p/1", some 0⟩, ⟨civil_a844, "", none⟩⟩,
  ⟨⟨civil_a846, "p/1", some 0⟩, ⟨civil_a844, "", none⟩⟩,
  ⟨⟨civil_a847, "p/2", some 1⟩, ⟨civil_a847, "p/1", some 0⟩⟩,
  ⟨⟨civil_a848, "p/2", some 1⟩, ⟨civil_a848, "p/1", some 0⟩⟩,
  ⟨⟨civil_a851, "p/1", some 0⟩, ⟨civil_a847, "p/1", some 0⟩⟩,
  ⟨⟨civil_a854, "p/1", some 0⟩, ⟨civil_a852, "", none⟩⟩,
  ⟨⟨civil_a854_2, "p/1", some 0⟩, ⟨civil_a844, "p/3", some 2⟩⟩,
  ⟨⟨civil_a854_2, "p/2", some 1⟩, ⟨civil_a854_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a854_2, "p/3", some 2⟩, ⟨civil_a854_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a854_2, "p/3", some 2⟩, ⟨civil_a854_2, "p/2", some 1⟩⟩,
  ⟨⟨civil_a854_2, "p/3", some 2⟩, ⟨civil_a844, "p/1", some 0⟩⟩,
  ⟨⟨civil_a854_2, "p/3", some 2⟩, ⟨civil_a844, "p/3", some 2⟩⟩,
  ⟨⟨civil_a855_2, "p/1", some 0⟩, ⟨civil_a844, "p/3", some 2⟩⟩,
  ⟨⟨civil_a855_2, "p/2", some 1⟩, ⟨civil_a855_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a855_2, "p/3", some 2⟩, ⟨civil_a855_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a855_2, "p/3", some 2⟩, ⟨civil_a855_2, "p/2", some 1⟩⟩
]

theorem civil_refs_014_checked : civil_refs_014.all Ref.ok = true := by decide +kernel

theorem civil_refs_014_sound : ∀ r ∈ civil_refs_014, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_014_checked

def civil_refs_015 : List Ref := [
  ⟨⟨civil_a855_2, "p/3", some 2⟩, ⟨civil_a844, "p/1", some 0⟩⟩,
  ⟨⟨civil_a855_2, "p/3", some 2⟩, ⟨civil_a844, "p/3", some 2⟩⟩,
  ⟨⟨civil_a864, "p/1", some 0⟩, ⟨civil_a862, "", none⟩⟩,
  ⟨⟨civil_a864, "p/1", some 0⟩, ⟨civil_a863, "", none⟩⟩,
  ⟨⟨civil_a864_2, "p/1", some 0⟩, ⟨civil_a837, "", none⟩⟩,
  ⟨⟨civil_a864_2, "p/1", some 0⟩, ⟨civil_a837_2, "", none⟩⟩,
  ⟨⟨civil_a865, "p/1", some 0⟩, ⟨civil_a845, "", none⟩⟩,
  ⟨⟨civil_a865, "p/1", some 0⟩, ⟨civil_a846, "", none⟩⟩,
  ⟨⟨civil_a865, "p/1", some 0⟩, ⟨civil_a848, "", none⟩⟩,
  ⟨⟨civil_a865, "p/1", some 0⟩, ⟨civil_a850, "", none⟩⟩,
  ⟨⟨civil_a865, "p/1", some 0⟩, ⟨civil_a851, "", none⟩⟩,
  ⟨⟨civil_a865, "p/1", some 0⟩, ⟨civil_a862, "", none⟩⟩,
  ⟨⟨civil_a865, "p/1", some 0⟩, ⟨civil_a863, "", none⟩⟩,
  ⟨⟨civil_a865, "p/2", some 1⟩, ⟨civil_a865, "p/1", some 0⟩⟩,
  ⟨⟨civil_a867, "p/2", some 1⟩, ⟨civil_a867, "p/1", some 0⟩⟩,
  ⟨⟨civil_a869, "p/3", some 2⟩, ⟨civil_a869, "p/1", some 0⟩⟩,
  ⟨⟨civil_a869, "p/3", some 2⟩, ⟨civil_a869, "p/2", some 1⟩⟩,
  ⟨⟨civil_a869, "p/3", some 2⟩, ⟨civil_a867, "p/1", some 0⟩⟩,
  ⟨⟨civil_a869, "p/3/i/1", some 3⟩, ⟨civil_a870, "p/2", some 4⟩⟩,
  ⟨⟨civil_a869, "p/4", some 5⟩, ⟨civil_a869, "p/3/i/1", some 3⟩⟩,
  ⟨⟨civil_a869, "p/5", some 6⟩, ⟨civil_a869, "p/1", some 0⟩⟩,
  ⟨⟨civil_a869, "p/5", some 6⟩, ⟨civil_a869, "p/2", some 1⟩⟩,
  ⟨⟨civil_a869, "p/5", some 6⟩, ⟨civil_a867, "p/1", some 0⟩⟩,
  ⟨⟨civil_a870, "p/1/i/1", some 1⟩, ⟨civil_a869, "p/1", some 0⟩⟩,
  ⟨⟨civil_a870, "p/1/i/1", some 1⟩, ⟨civil_a869, "p/2", some 1⟩⟩,
  ⟨⟨civil_a870, "p/2", some 4⟩, ⟨civil_a867, "p/1", some 0⟩⟩,
  ⟨⟨civil_a870, "p/3", some 7⟩, ⟨civil_a870, "p/1", some 0⟩⟩,
  ⟨⟨civil_a870, "p/3", some 7⟩, ⟨civil_a867, "p/1", some 0⟩⟩,
  ⟨⟨civil_a873, "p/2", some 1⟩, ⟨civil_a867, "", none⟩⟩,
  ⟨⟨civil_a873, "p/3", some 2⟩, ⟨civil_a873, "p/1", some 0⟩⟩,
  ⟨⟨civil_a873, "p/3", some 2⟩, ⟨civil_a871, "p/1", some 0⟩⟩,
  ⟨⟨civil_a881, "p/1", some 0⟩, ⟨civil_a866, "", none⟩⟩
]

theorem civil_refs_015_checked : civil_refs_015.all Ref.ok = true := by decide +kernel

theorem civil_refs_015_sound : ∀ r ∈ civil_refs_015, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_015_checked

def civil_refs_016 : List Ref := [
  ⟨⟨civil_a881, "p/1", some 0⟩, ⟨civil_a867, "", none⟩⟩,
  ⟨⟨civil_a881, "p/1", some 0⟩, ⟨civil_a869, "", none⟩⟩,
  ⟨⟨civil_a881, "p/1", some 0⟩, ⟨civil_a871, "", none⟩⟩,
  ⟨⟨civil_a881, "p/1", some 0⟩, ⟨civil_a873, "", none⟩⟩,
  ⟨⟨civil_a881, "p/1", some 0⟩, ⟨civil_a874, "", none⟩⟩,
  ⟨⟨civil_a881, "p/1", some 0⟩, ⟨civil_a877, "", none⟩⟩,
  ⟨⟨civil_a882, "p/1", some 0⟩, ⟨civil_a814, "", none⟩⟩,
  ⟨⟨civil_a883, "p/1/i/2", some 2⟩, ⟨civil_a867, "p/1", some 0⟩⟩,
  ⟨⟨civil_a883, "p/1/i/2", some 2⟩, ⟨civil_a873, "p/2", some 1⟩⟩,
  ⟨⟨civil_a883, "p/1/i/2", some 2⟩, ⟨civil_a869, "p/2", some 1⟩⟩,
  ⟨⟨civil_a883, "p/1/i/2", some 2⟩, ⟨civil_a877, "", none⟩⟩,
  ⟨⟨civil_a884, "p/1/i/1", some 1⟩, ⟨civil_a866, "", none⟩⟩,
  ⟨⟨civil_a884, "p/1/i/1", some 1⟩, ⟨civil_a869, "p/1", some 0⟩⟩,
  ⟨⟨civil_a884, "p/1/i/1", some 1⟩, ⟨civil_a869, "p/3/i/2", some 4⟩⟩,
  ⟨⟨civil_a884, "p/1/i/1", some 1⟩, ⟨civil_a870, "p/1", some 0⟩⟩,
  ⟨⟨civil_a884, "p/1/i/1", some 1⟩, ⟨civil_a871, "p/1", some 0⟩⟩,
  ⟨⟨civil_a884, "p/1/i/1", some 1⟩, ⟨civil_a873, "p/1", some 0⟩⟩,
  ⟨⟨civil_a884, "p/1/i/1", some 1⟩, ⟨civil_a874, "", none⟩⟩,
  ⟨⟨civil_a884, "p/2", some 4⟩, ⟨civil_a867, "p/2", some 1⟩⟩,
  ⟨⟨civil_a885, "p/1", some 0⟩, ⟨civil_a866, "", none⟩⟩,
  ⟨⟨civil_a886, "p/1", some 0⟩, ⟨civil_a869, "p/1", some 0⟩⟩,
  ⟨⟨civil_a886, "p/1", some 0⟩, ⟨civil_a869, "p/3/i/2", some 4⟩⟩,
  ⟨⟨civil_a886, "p/1", some 0⟩, ⟨civil_a870, "p/1", some 0⟩⟩,
  ⟨⟨civil_a886, "p/1", some 0⟩, ⟨civil_a871, "p/1", some 0⟩⟩,
  ⟨⟨civil_a887, "p/1", some 0⟩, ⟨civil_a873, "p/1", some 0⟩⟩,
  ⟨⟨civil_a888, "p/1", some 0⟩, ⟨civil_a874, "", none⟩⟩,
  ⟨⟨civil_a889, "p/1", some 0⟩, ⟨civil_a866, "", none⟩⟩,
  ⟨⟨civil_a891, "p/1", some 0⟩, ⟨civil_a869, "p/1", some 0⟩⟩,
  ⟨⟨civil_a891, "p/1", some 0⟩, ⟨civil_a869, "p/3/i/2", some 4⟩⟩,
  ⟨⟨civil_a891, "p/1", some 0⟩, ⟨civil_a870, "p/1", some 0⟩⟩,
  ⟨⟨civil_a891, "p/2", some 1⟩, ⟨civil_a871, "p/1", some 0⟩⟩,
  ⟨⟨civil_a893, "p/1", some 0⟩, ⟨civil_a873, "p/1", some 0⟩⟩
]

theorem civil_refs_016_checked : civil_refs_016.all Ref.ok = true := by decide +kernel

theorem civil_refs_016_sound : ∀ r ∈ civil_refs_016, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_016_checked

def civil_refs_017 : List Ref := [
  ⟨⟨civil_a894, "p/1", some 0⟩, ⟨civil_a869, "p/1", some 0⟩⟩,
  ⟨⟨civil_a894, "p/1", some 0⟩, ⟨civil_a869, "p/3/i/2", some 4⟩⟩,
  ⟨⟨civil_a894, "p/1", some 0⟩, ⟨civil_a870, "p/1", some 0⟩⟩,
  ⟨⟨civil_a894, "p/1", some 0⟩, ⟨civil_a871, "p/1", some 0⟩⟩,
  ⟨⟨civil_a894, "p/1", some 0⟩, ⟨civil_a873, "p/1", some 0⟩⟩,
  ⟨⟨civil_a894, "p/1", some 0⟩, ⟨civil_a874, "", none⟩⟩,
  ⟨⟨civil_a896, "p/1", some 0⟩, ⟨civil_a884, "p/1/i/2", some 2⟩⟩,
  ⟨⟨civil_a897, "p/1", some 0⟩, ⟨civil_a806, "", none⟩⟩,
  ⟨⟨civil_a897, "p/1", some 0⟩, ⟨civil_a823, "", none⟩⟩,
  ⟨⟨civil_a897, "p/1", some 0⟩, ⟨civil_a824, "", none⟩⟩,
  ⟨⟨civil_a903, "p/1", some 0⟩, ⟨civil_a898, "", none⟩⟩,
  ⟨⟨civil_a903, "p/1", some 0⟩, ⟨civil_a902, "", none⟩⟩,
  ⟨⟨civil_a904, "p/1", some 0⟩, ⟨civil_a823, "", none⟩⟩,
  ⟨⟨civil_a904, "p/1", some 0⟩, ⟨civil_a878, "", none⟩⟩,
  ⟨⟨civil_a905, "p/1", some 0⟩, ⟨civil_a906, "", none⟩⟩,
  ⟨⟨civil_a906, "p/1", some 0⟩, ⟨civil_a869, "p/2", some 1⟩⟩,
  ⟨⟨civil_a906, "p/1", some 0⟩, ⟨civil_a777, "", none⟩⟩,
  ⟨⟨civil_a906, "p/2", some 1⟩, ⟨civil_a870, "p/1", some 0⟩⟩,
  ⟨⟨civil_a907, "p/1", some 0⟩, ⟨civil_a905, "p/1/i/1", some 1⟩⟩,
  ⟨⟨civil_a907, "p/1", some 0⟩, ⟨civil_a905, "p/1/i/2", some 2⟩⟩,
  ⟨⟨civil_a907, "p/1", some 0⟩, ⟨civil_a905, "p/1/i/4", some 4⟩⟩,
  ⟨⟨civil_a908, "p/1", some 0⟩, ⟨civil_a806, "", none⟩⟩,
  ⟨⟨civil_a908_2, "p/2", some 6⟩, ⟨civil_a908_2, "p/1/i/3", some 3⟩⟩,
  ⟨⟨civil_a908_2, "p/2", some 6⟩, ⟨civil_a908_2, "p/1/i/4", some 4⟩⟩,
  ⟨⟨civil_a908_2, "p/2", some 6⟩, ⟨civil_a908_2, "p/1/i/5", some 5⟩⟩,
  ⟨⟨civil_a908_2, "p/2", some 6⟩, ⟨civil_a908_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a908_2, "p/2/i/1", some 7⟩, ⟨civil_a908_2, "p/2/i/2", some 8⟩⟩,
  ⟨⟨civil_a908_2, "p/2/i/1", some 7⟩, ⟨civil_a908_2, "p/2/i/3", some 9⟩⟩,
  ⟨⟨civil_a908_2, "p/3", some 10⟩, ⟨civil_a908_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a908_3, "p/2", some 1⟩, ⟨civil_a908_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a908_4, "p/1", some 0⟩, ⟨civil_a908_2, "p/1/i/3", some 3⟩⟩,
  ⟨⟨civil_a908_4, "p/2", some 1⟩, ⟨civil_a883, "", none⟩⟩
]

theorem civil_refs_017_checked : civil_refs_017.all Ref.ok = true := by decide +kernel

theorem civil_refs_017_sound : ∀ r ∈ civil_refs_017, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_017_checked

def civil_refs_018 : List Ref := [
  ⟨⟨civil_a908_4, "p/2", some 1⟩, ⟨civil_a884, "", none⟩⟩,
  ⟨⟨civil_a908_5, "p/2", some 3⟩, ⟨civil_a898, "", none⟩⟩,
  ⟨⟨civil_a908_5, "p/2", some 3⟩, ⟨civil_a905, "", none⟩⟩,
  ⟨⟨civil_a908_6, "p/1", some 0⟩, ⟨civil_a908_2, "p/3", some 10⟩⟩,
  ⟨⟨civil_a908_6, "p/1", some 0⟩, ⟨civil_a908_5, "p/1/i/2", some 2⟩⟩,
  ⟨⟨civil_a908_7, "p/2", some 1⟩, ⟨civil_a908_7, "p/1", some 0⟩⟩,
  ⟨⟨civil_a909_2, "p/1", some 0⟩, ⟨civil_a909, "p/4", some 3⟩⟩,
  ⟨⟨civil_a909_2, "p/1", some 0⟩, ⟨civil_a909, "p/6", some 5⟩⟩,
  ⟨⟨civil_a909_2, "p/3", some 2⟩, ⟨civil_a909_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a909_2, "p/3", some 2⟩, ⟨civil_a909_2, "p/2", some 1⟩⟩,
  ⟨⟨civil_a909_2, "p/4", some 3⟩, ⟨civil_a909_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a909_2, "p/4", some 3⟩, ⟨civil_a909_2, "p/2", some 1⟩⟩,
  ⟨⟨civil_a909_2, "p/4", some 3⟩, ⟨civil_a909_2, "p/3", some 2⟩⟩,
  ⟨⟨civil_a909_2, "p/5", some 4⟩, ⟨civil_a909_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a909_2, "p/5", some 4⟩, ⟨civil_a909_2, "p/4", some 3⟩⟩,
  ⟨⟨civil_a909_2, "p/5", some 4⟩, ⟨civil_a25, "", none⟩⟩,
  ⟨⟨civil_a909_2, "p/5", some 4⟩, ⟨civil_a954, "", none⟩⟩,
  ⟨⟨civil_a909_2, "p/6", some 8⟩, ⟨civil_a909_2, "p/3", some 2⟩⟩,
  ⟨⟨civil_a909_2, "p/6", some 8⟩, ⟨civil_a909_2, "p/4", some 3⟩⟩,
  ⟨⟨civil_a918, "p/2", some 1⟩, ⟨civil_a918, "p/1", some 0⟩⟩,
  ⟨⟨civil_a918, "p/2", some 1⟩, ⟨civil_a777, "", none⟩⟩,
  ⟨⟨civil_a918, "p/3", some 2⟩, ⟨civil_a918, "p/2", some 1⟩⟩,
  ⟨⟨civil_a918, "p/4", some 3⟩, ⟨civil_a24, "p/1", some 0⟩⟩,
  ⟨⟨civil_a918, "p/4", some 3⟩, ⟨civil_a24, "p/2", some 1⟩⟩,
  ⟨⟨civil_a918, "p/4", some 3⟩, ⟨civil_a24, "p/4", some 3⟩⟩,
  ⟨⟨civil_a918, "p/4", some 3⟩, ⟨civil_a25, "", none⟩⟩,
  ⟨⟨civil_a918, "p/4", some 3⟩, ⟨civil_a26, "p/1", some 0⟩⟩,
  ⟨⟨civil_a918, "p/4", some 3⟩, ⟨civil_a26, "p/2", some 1⟩⟩,
  ⟨⟨civil_a919, "p/1", some 0⟩, ⟨civil_a691, "", none⟩⟩,
  ⟨⟨civil_a919, "p/1", some 0⟩, ⟨civil_a692, "", none⟩⟩,
  ⟨⟨civil_a923, "p/2", some 1⟩, ⟨civil_a923, "p/1", some 0⟩⟩,
  ⟨⟨civil_a925_2, "p/1", some 0⟩, ⟨civil_a924, "", none⟩⟩
]

theorem civil_refs_018_checked : civil_refs_018.all Ref.ok = true := by decide +kernel

theorem civil_refs_018_sound : ∀ r ∈ civil_refs_018, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_018_checked

def civil_refs_019 : List Ref := [
  ⟨⟨civil_a925_2, "p/1", some 0⟩, ⟨civil_a924, "", none⟩⟩,
  ⟨⟨civil_a925_2, "p/1", some 0⟩, ⟨civil_a924_2, "", none⟩⟩,
  ⟨⟨civil_a925_2, "p/1", some 0⟩, ⟨civil_a925, "", none⟩⟩,
  ⟨⟨civil_a925_2, "p/2", some 1⟩, ⟨civil_a924, "", none⟩⟩,
  ⟨⟨civil_a925_2, "p/2", some 1⟩, ⟨civil_a924_2, "", none⟩⟩,
  ⟨⟨civil_a925_2, "p/2", some 1⟩, ⟨civil_a925, "", none⟩⟩,
  ⟨⟨civil_a925_2, "p/2", some 1⟩, ⟨civil_a922_2, "", none⟩⟩,
  ⟨⟨civil_a925_3, "p/1", some 0⟩, ⟨civil_a924, "", none⟩⟩,
  ⟨⟨civil_a925_3, "p/1", some 0⟩, ⟨civil_a924_2, "", none⟩⟩,
  ⟨⟨civil_a925_3, "p/1", some 0⟩, ⟨civil_a925, "", none⟩⟩,
  ⟨⟨civil_a926, "p/1", some 0⟩, ⟨civil_a924, "", none⟩⟩,
  ⟨⟨civil_a926, "p/1", some 0⟩, ⟨civil_a924_2, "", none⟩⟩,
  ⟨⟨civil_a926, "p/1", some 0⟩, ⟨civil_a925, "", none⟩⟩,
  ⟨⟨civil_a927, "p/2", some 1⟩, ⟨civil_a927, "p/1", some 0⟩⟩,
  ⟨⟨civil_a927_2, "p/1", some 0⟩, ⟨civil_a909, "p/4", some 3⟩⟩,
  ⟨⟨civil_a927_2, "p/1", some 0⟩, ⟨civil_a909, "p/6", some 5⟩⟩,
  ⟨⟨civil_a927_2, "p/1", some 0⟩, ⟨civil_a909_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a927_2, "p/1", some 0⟩, ⟨civil_a909_2, "p/3", some 2⟩⟩,
  ⟨⟨civil_a927_2, "p/1", some 0⟩, ⟨civil_a909_2, "p/5", some 4⟩⟩,
  ⟨⟨civil_a927_2, "p/1", some 0⟩, ⟨civil_a927_2, "p/1/i/1_3", some 3⟩⟩,
  ⟨⟨civil_a927_2, "p/1", some 0⟩, ⟨civil_a927_2, "p/1/i/2", some 4⟩⟩,
  ⟨⟨civil_a927_2, "p/1", some 0⟩, ⟨civil_a927_2, "p/1/i/3", some 5⟩⟩,
  ⟨⟨civil_a927_2, "p/1/i/1", some 1⟩, ⟨civil_a924, "", none⟩⟩,
  ⟨⟨civil_a927_2, "p/1/i/1_2", some 2⟩, ⟨civil_a924, "", none⟩⟩,
  ⟨⟨civil_a927_2, "p/1/i/1_3", some 3⟩, ⟨civil_a924_2, "", none⟩⟩,
  ⟨⟨civil_a927_2, "p/1/i/2", some 4⟩, ⟨civil_a925, "", none⟩⟩,
  ⟨⟨civil_a927_2, "p/1/i/3", some 5⟩, ⟨civil_a927, "p/1", some 0⟩⟩,
  ⟨⟨civil_a927_2, "p/2", some 7⟩, ⟨civil_a927_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a927_2, "p/2/i/1", some 8⟩, ⟨civil_a926, "", none⟩⟩,
  ⟨⟨civil_a927_2, "p/2/i/2", some 9⟩, ⟨civil_a927, "p/2", some 1⟩⟩,
  ⟨⟨civil_a928, "p/1", some 0⟩, ⟨civil_a924, "", none⟩⟩,
  ⟨⟨civil_a928, "p/1", some 0⟩, ⟨civil_a924_2, "", none⟩⟩
]

theorem civil_refs_019_checked : civil_refs_019.all Ref.ok = true := by decide +kernel

theorem civil_refs_019_sound : ∀ r ∈ civil_refs_019, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_019_checked

def civil_refs_020 : List Ref := [
  ⟨⟨civil_a928, "p/1", some 0⟩, ⟨civil_a925, "", none⟩⟩,
  ⟨⟨civil_a928, "p/1", some 0⟩, ⟨civil_a927, "p/1", some 0⟩⟩,
  ⟨⟨civil_a931, "p/2", some 1⟩, ⟨civil_a931, "p/1", some 0⟩⟩,
  ⟨⟨civil_a932, "p/1", some 0⟩, ⟨civil_a931, "", none⟩⟩,
  ⟨⟨civil_a932, "p/2", some 1⟩, ⟨civil_a924, "", none⟩⟩,
  ⟨⟨civil_a932, "p/2", some 1⟩, ⟨civil_a924_2, "", none⟩⟩,
  ⟨⟨civil_a932, "p/2", some 1⟩, ⟨civil_a925, "", none⟩⟩,
  ⟨⟨civil_a936, "p/1", some 0⟩, ⟨civil_a929, "", none⟩⟩,
  ⟨⟨civil_a936, "p/3", some 2⟩, ⟨civil_a936, "p/2", some 1⟩⟩,
  ⟨⟨civil_a937, "p/1/i/9", some 9⟩, ⟨civil_a937, "p/1/i/8", some 8⟩⟩,
  ⟨⟨civil_a938, "p/2", some 1⟩, ⟨civil_a938, "p/1", some 0⟩⟩,
  ⟨⟨civil_a938, "p/4", some 3⟩, ⟨civil_a938, "p/2", some 1⟩⟩,
  ⟨⟨civil_a938, "p/4", some 3⟩, ⟨civil_a938, "p/3", some 2⟩⟩,
  ⟨⟨civil_a940_3, "p/1", some 0⟩, ⟨civil_a940_2, "", none⟩⟩,
  ⟨⟨civil_a940_5, "p/1", some 0⟩, ⟨civil_a779, "", none⟩⟩,
  ⟨⟨civil_a940_7, "p/1", some 0⟩, ⟨civil_a681, "", none⟩⟩,
  ⟨⟨civil_a940_7, "p/1", some 0⟩, ⟨civil_a691, "", none⟩⟩,
  ⟨⟨civil_a940_7, "p/1", some 0⟩, ⟨civil_a692, "", none⟩⟩,
  ⟨⟨civil_a940_7, "p/1", some 0⟩, ⟨civil_a930, "p/2", some 1⟩⟩,
  ⟨⟨civil_a940_7, "p/1", some 0⟩, ⟨civil_a930, "p/3", some 2⟩⟩,
  ⟨⟨civil_a940_7, "p/1", some 0⟩, ⟨civil_a936, "p/3", some 2⟩⟩,
  ⟨⟨civil_a940_7, "p/1", some 0⟩, ⟨civil_a936, "p/4", some 3⟩⟩,
  ⟨⟨civil_a940_7, "p/1", some 0⟩, ⟨civil_a937, "", none⟩⟩,
  ⟨⟨civil_a940_7, "p/1", some 0⟩, ⟨civil_a939, "", none⟩⟩,
  ⟨⟨civil_a940_7, "p/1", some 0⟩, ⟨civil_a940, "", none⟩⟩,
  ⟨⟨civil_a940_7, "p/1", some 0⟩, ⟨civil_a947_2, "p/3", some 2⟩⟩,
  ⟨⟨civil_a940_7, "p/1", some 0⟩, ⟨civil_a947_2, "p/5", some 4⟩⟩,
  ⟨⟨civil_a940_7, "p/1", some 0⟩, ⟨civil_a949_2, "", none⟩⟩,
  ⟨⟨civil_a940_7, "p/1", some 0⟩, ⟨civil_a955, "", none⟩⟩,
  ⟨⟨civil_a940_7, "p/1", some 0⟩, ⟨civil_a955_2, "", none⟩⟩,
  ⟨⟨civil_a941, "p/2", some 1⟩, ⟨civil_a941, "p/1", some 0⟩⟩,
  ⟨⟨civil_a942, "p/2", some 1⟩, ⟨civil_a942, "p/1", some 0⟩⟩
]

theorem civil_refs_020_checked : civil_refs_020.all Ref.ok = true := by decide +kernel

theorem civil_refs_020_sound : ∀ r ∈ civil_refs_020, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_020_checked

def civil_refs_021 : List Ref := [
  ⟨⟨civil_a945, "p/1", some 0⟩, ⟨civil_a913, "", none⟩⟩,
  ⟨⟨civil_a945, "p/1", some 0⟩, ⟨civil_a914, "", none⟩⟩,
  ⟨⟨civil_a946, "p/1", some 0⟩, ⟨civil_a924_2, "", none⟩⟩,
  ⟨⟨civil_a946, "p/1", some 0⟩, ⟨civil_a925, "", none⟩⟩,
  ⟨⟨civil_a946, "p/1", some 0⟩, ⟨civil_a927, "p/1", some 0⟩⟩,
  ⟨⟨civil_a947_2, "p/4", some 3⟩, ⟨civil_a947_2, "p/3", some 2⟩⟩,
  ⟨⟨civil_a948, "p/2", some 1⟩, ⟨civil_a948, "p/1", some 0⟩⟩,
  ⟨⟨civil_a949, "p/2", some 1⟩, ⟨civil_a920, "", none⟩⟩,
  ⟨⟨civil_a949, "p/2", some 1⟩, ⟨civil_a949, "p/1", some 0⟩⟩,
  ⟨⟨civil_a949_2, "p/2", some 1⟩, ⟨civil_a949_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a949_3, "p/1", some 0⟩, ⟨civil_a921, "", none⟩⟩,
  ⟨⟨civil_a951, "p/2", some 1⟩, ⟨civil_a951, "p/1", some 0⟩⟩,
  ⟨⟨civil_a952, "p/1", some 0⟩, ⟨civil_a950, "", none⟩⟩,
  ⟨⟨civil_a952, "p/1", some 0⟩, ⟨civil_a951, "", none⟩⟩,
  ⟨⟨civil_a952, "p/1", some 0⟩, ⟨civil_a15, "", none⟩⟩,
  ⟨⟨civil_a954, "p/1", some 0⟩, ⟨civil_a777, "", none⟩⟩,
  ⟨⟨civil_a956, "p/1", some 0⟩, ⟨civil_a681, "", none⟩⟩,
  ⟨⟨civil_a956, "p/1", some 0⟩, ⟨civil_a918, "", none⟩⟩,
  ⟨⟨civil_a957, "p/2", some 1⟩, ⟨civil_a957, "p/1", some 0⟩⟩,
  ⟨⟨civil_a959, "p/1", some 0⟩, ⟨civil_a691, "", none⟩⟩,
  ⟨⟨civil_a959, "p/1", some 0⟩, ⟨civil_a692, "", none⟩⟩,
  ⟨⟨civil_a959_3, "p/1", some 0⟩, ⟨civil_a959_2, "", none⟩⟩,
  ⟨⟨civil_a959_3, "p/2", some 1⟩, ⟨civil_a930, "p/2", some 1⟩⟩,
  ⟨⟨civil_a959_3, "p/2", some 1⟩, ⟨civil_a930, "p/3", some 2⟩⟩,
  ⟨⟨civil_a959_3, "p/2", some 1⟩, ⟨civil_a936, "p/2", some 1⟩⟩,
  ⟨⟨civil_a959_3, "p/2", some 1⟩, ⟨civil_a936, "p/4", some 3⟩⟩,
  ⟨⟨civil_a959_3, "p/2", some 1⟩, ⟨civil_a937, "", none⟩⟩,
  ⟨⟨civil_a959_3, "p/2", some 1⟩, ⟨civil_a939, "", none⟩⟩,
  ⟨⟨civil_a959_3, "p/2", some 1⟩, ⟨civil_a940, "", none⟩⟩,
  ⟨⟨civil_a959_3, "p/2", some 1⟩, ⟨civil_a949_3, "", none⟩⟩,
  ⟨⟨civil_a959_4, "p/2", some 1⟩, ⟨civil_a938, "p/3", some 2⟩⟩,
  ⟨⟨civil_a959_4, "p/2", some 1⟩, ⟨civil_a938, "p/4", some 3⟩⟩
]

theorem civil_refs_021_checked : civil_refs_021.all Ref.ok = true := by decide +kernel

theorem civil_refs_021_sound : ∀ r ∈ civil_refs_021, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_021_checked

def civil_refs_022 : List Ref := [
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a681, "", none⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a691, "", none⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a692, "", none⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a930, "p/2", some 1⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a930, "p/3", some 2⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a936, "p/3", some 2⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a936, "p/4", some 3⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a937, "", none⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a939, "", none⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a940, "", none⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a940_3, "p/2", some 1⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a940_5, "", none⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a940_6, "", none⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a947_2, "p/3", some 2⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a947_2, "p/5", some 4⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a949_2, "", none⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a955, "", none⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a955_2, "", none⟩⟩,
  ⟨⟨civil_a959_5, "p/2", some 1⟩, ⟨civil_a940_6, "p/3", some 2⟩⟩,
  ⟨⟨civil_a959_6, "p/1", some 0⟩, ⟨civil_a681, "", none⟩⟩,
  ⟨⟨civil_a959_6, "p/1", some 0⟩, ⟨civil_a920, "", none⟩⟩,
  ⟨⟨civil_a959_6, "p/1", some 0⟩, ⟨civil_a947, "", none⟩⟩,
  ⟨⟨civil_a959_6, "p/1", some 0⟩, ⟨civil_a947_2, "", none⟩⟩,
  ⟨⟨civil_a959_6, "p/1", some 0⟩, ⟨civil_a949, "", none⟩⟩,
  ⟨⟨civil_a959_6, "p/1", some 0⟩, ⟨civil_a949_2, "", none⟩⟩,
  ⟨⟨civil_a959_6, "p/1", some 0⟩, ⟨civil_a949_3, "", none⟩⟩,
  ⟨⟨civil_a959_6, "p/1", some 0⟩, ⟨civil_a950, "", none⟩⟩,
  ⟨⟨civil_a959_6, "p/1", some 0⟩, ⟨civil_a955, "", none⟩⟩,
  ⟨⟨civil_a959_6, "p/1", some 0⟩, ⟨civil_a955_2, "", none⟩⟩,
  ⟨⟨civil_a959_7, "p/1", some 0⟩, ⟨civil_a691, "", none⟩⟩,
  ⟨⟨civil_a959_7, "p/1", some 0⟩, ⟨civil_a692, "", none⟩⟩,
  ⟨⟨civil_a959_7, "p/1", some 0⟩, ⟨civil_a957, "", none⟩⟩
]

theorem civil_refs_022_checked : civil_refs_022.all Ref.ok = true := by decide +kernel

theorem civil_refs_022_sound : ∀ r ∈ civil_refs_022, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_022_checked

def civil_refs_023 : List Ref := [
  ⟨⟨civil_a959_7, "p/1", some 0⟩, ⟨civil_a958, "", none⟩⟩,
  ⟨⟨civil_a959_9, "p/1", some 0⟩, ⟨civil_a959_8, "", none⟩⟩,
  ⟨⟨civil_a959_9, "p/2", some 1⟩, ⟨civil_a930, "p/2", some 1⟩⟩,
  ⟨⟨civil_a959_9, "p/2", some 1⟩, ⟨civil_a930, "p/3", some 2⟩⟩,
  ⟨⟨civil_a959_9, "p/2", some 1⟩, ⟨civil_a936, "p/2", some 1⟩⟩,
  ⟨⟨civil_a959_9, "p/2", some 1⟩, ⟨civil_a936, "p/4", some 3⟩⟩,
  ⟨⟨civil_a959_9, "p/2", some 1⟩, ⟨civil_a937, "", none⟩⟩,
  ⟨⟨civil_a959_9, "p/2", some 1⟩, ⟨civil_a939, "", none⟩⟩,
  ⟨⟨civil_a959_9, "p/2", some 1⟩, ⟨civil_a940, "", none⟩⟩,
  ⟨⟨civil_a959_10, "p/2", some 1⟩, ⟨civil_a681, "", none⟩⟩,
  ⟨⟨civil_a959_10, "p/2", some 1⟩, ⟨civil_a691, "", none⟩⟩,
  ⟨⟨civil_a959_10, "p/2", some 1⟩, ⟨civil_a692, "", none⟩⟩,
  ⟨⟨civil_a959_10, "p/2", some 1⟩, ⟨civil_a930, "p/2", some 1⟩⟩,
  ⟨⟨civil_a959_10, "p/2", some 1⟩, ⟨civil_a930, "p/3", some 2⟩⟩,
  ⟨⟨civil_a959_10, "p/2", some 1⟩, ⟨civil_a936, "p/3", some 2⟩⟩,
  ⟨⟨civil_a959_10, "p/2", some 1⟩, ⟨civil_a936, "p/4", some 3⟩⟩,
  ⟨⟨civil_a959_10, "p/2", some 1⟩, ⟨civil_a937, "", none⟩⟩,
  ⟨⟨civil_a959_10, "p/2", some 1⟩, ⟨civil_a939, "", none⟩⟩,
  ⟨⟨civil_a959_10, "p/2", some 1⟩, ⟨civil_a940, "", none⟩⟩,
  ⟨⟨civil_a959_10, "p/2", some 1⟩, ⟨civil_a940_5, "", none⟩⟩,
  ⟨⟨civil_a959_10, "p/2", some 1⟩, ⟨civil_a940_6, "", none⟩⟩,
  ⟨⟨civil_a959_10, "p/2", some 1⟩, ⟨civil_a949_2, "", none⟩⟩,
  ⟨⟨civil_a959_10, "p/2", some 1⟩, ⟨civil_a955, "", none⟩⟩,
  ⟨⟨civil_a959_10, "p/2", some 1⟩, ⟨civil_a955_2, "", none⟩⟩,
  ⟨⟨civil_a959_11, "p/2", some 1⟩, ⟨civil_a959_11, "p/1", some 0⟩⟩,
  ⟨⟨civil_a959_12, "p/1", some 0⟩, ⟨civil_a681, "", none⟩⟩,
  ⟨⟨civil_a959_12, "p/1", some 0⟩, ⟨civil_a920, "", none⟩⟩,
  ⟨⟨civil_a959_12, "p/1", some 0⟩, ⟨civil_a947, "", none⟩⟩,
  ⟨⟨civil_a959_12, "p/1", some 0⟩, ⟨civil_a949_2, "", none⟩⟩,
  ⟨⟨civil_a959_12, "p/1", some 0⟩, ⟨civil_a953, "", none⟩⟩,
  ⟨⟨civil_a959_12, "p/1", some 0⟩, ⟨civil_a955, "", none⟩⟩,
  ⟨⟨civil_a959_12, "p/1", some 0⟩, ⟨civil_a955_2, "", none⟩⟩
]

theorem civil_refs_023_checked : civil_refs_023.all Ref.ok = true := by decide +kernel

theorem civil_refs_023_sound : ∀ r ∈ civil_refs_023, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_023_checked

def civil_refs_024 : List Ref := [
  ⟨⟨civil_a959_13, "p/1", some 0⟩, ⟨civil_a691, "", none⟩⟩,
  ⟨⟨civil_a959_13, "p/1", some 0⟩, ⟨civil_a692, "", none⟩⟩,
  ⟨⟨civil_a959_13, "p/1", some 0⟩, ⟨civil_a957, "", none⟩⟩,
  ⟨⟨civil_a959_13, "p/1", some 0⟩, ⟨civil_a958, "", none⟩⟩,
  ⟨⟨civil_a959_15, "p/2", some 1⟩, ⟨civil_a959_15, "p/1", some 0⟩⟩,
  ⟨⟨civil_a959_15, "p/4", some 3⟩, ⟨civil_a959_15, "p/3", some 2⟩⟩,
  ⟨⟨civil_a959_15, "p/5", some 4⟩, ⟨civil_a940_5, "", none⟩⟩,
  ⟨⟨civil_a959_16, "p/3", some 2⟩, ⟨civil_a940_6, "p/2", some 1⟩⟩,
  ⟨⟨civil_a959_16, "p/3", some 2⟩, ⟨civil_a940_6, "p/3", some 2⟩⟩,
  ⟨⟨civil_a959_16, "p/3", some 2⟩, ⟨civil_a940_7, "", none⟩⟩,
  ⟨⟨civil_a959_16, "p/3", some 2⟩, ⟨civil_a953, "", none⟩⟩,
  ⟨⟨civil_a959_17, "p/1", some 0⟩, ⟨civil_a937, "", none⟩⟩,
  ⟨⟨civil_a976, "p/2", some 1⟩, ⟨civil_a976, "p/1", some 0⟩⟩,
  ⟨⟨civil_a999, "p/2", some 1⟩, ⟨civil_a999, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1000, "p/2", some 5⟩, ⟨civil_a1000, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1001, "p/1", some 0⟩, ⟨civil_a1000, "p/1/i/1", some 1⟩⟩,
  ⟨⟨civil_a1001, "p/1", some 0⟩, ⟨civil_a1000, "p/1/i/3", some 3⟩⟩,
  ⟨⟨civil_a1001, "p/1", some 0⟩, ⟨civil_a1004, "", none⟩⟩,
  ⟨⟨civil_a1001, "p/1", some 0⟩, ⟨civil_a1004_2, "", none⟩⟩,
  ⟨⟨civil_a1003, "p/1", some 0⟩, ⟨civil_a1000, "p/1/i/1", some 1⟩⟩,
  ⟨⟨civil_a1003, "p/1", some 0⟩, ⟨civil_a1000, "p/1/i/2", some 2⟩⟩,
  ⟨⟨civil_a1003, "p/2", some 1⟩, ⟨civil_a1001, "", none⟩⟩,
  ⟨⟨civil_a1003, "p/2", some 1⟩, ⟨civil_a1001, "", none⟩⟩,
  ⟨⟨civil_a1004_2, "p/1", some 0⟩, ⟨civil_a1068, "", none⟩⟩,
  ⟨⟨civil_a1004_2, "p/1/i/2", some 2⟩, ⟨civil_a1004, "", none⟩⟩,
  ⟨⟨civil_a1004_2, "p/2", some 3⟩, ⟨civil_a1004_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1004_2, "p/3", some 4⟩, ⟨civil_a1004_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1004_2, "p/3/i/2", some 6⟩, ⟨civil_a1004, "", none⟩⟩,
  ⟨⟨civil_a1004_2, "p/4", some 7⟩, ⟨civil_a1004_2, "p/3", some 4⟩⟩,
  ⟨⟨civil_a1004_2, "p/4", some 7⟩, ⟨civil_a1004_2, "p/3", some 4⟩⟩,
  ⟨⟨civil_a1004_2, "p/5", some 8⟩, ⟨civil_a1004_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1004_2, "p/5", some 8⟩, ⟨civil_a1004_2, "p/3", some 4⟩⟩
]

theorem civil_refs_024_checked : civil_refs_024.all Ref.ok = true := by decide +kernel

theorem civil_refs_024_sound : ∀ r ∈ civil_refs_024, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_024_checked

def civil_refs_025 : List Ref := [
  ⟨⟨civil_a1004_2, "p/5", some 8⟩, ⟨civil_a1004_2, "p/4", some 7⟩⟩,
  ⟨⟨civil_a1004_2, "p/7", some 10⟩, ⟨civil_a1004_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1004_2, "p/7", some 10⟩, ⟨civil_a1004_2, "p/3", some 4⟩⟩,
  ⟨⟨civil_a1004_2, "p/7", some 10⟩, ⟨civil_a1004_2, "p/4", some 7⟩⟩,
  ⟨⟨civil_a1004_2, "p/8", some 11⟩, ⟨civil_a1004_2, "p/7", some 10⟩⟩,
  ⟨⟨civil_a1004_2, "p/8", some 11⟩, ⟨civil_a24, "", none⟩⟩,
  ⟨⟨civil_a1004_2, "p/8", some 11⟩, ⟨civil_a26, "", none⟩⟩,
  ⟨⟨civil_a1008_2, "p/1", some 0⟩, ⟨civil_a1009, "", none⟩⟩,
  ⟨⟨civil_a1008_2, "p/1", some 0⟩, ⟨civil_a1010, "", none⟩⟩,
  ⟨⟨civil_a1008_2, "p/2", some 1⟩, ⟨civil_a1008_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1008_2, "p/2", some 1⟩, ⟨civil_a1008_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1008_2, "p/4", some 3⟩, ⟨civil_a1008_2, "p/2", some 1⟩⟩,
  ⟨⟨civil_a1008_2, "p/4", some 3⟩, ⟨civil_a1013, "p/2", some 1⟩⟩,
  ⟨⟨civil_a1008_2, "p/4", some 3⟩, ⟨civil_a1014, "", none⟩⟩,
  ⟨⟨civil_a1010, "p/1", some 0⟩, ⟨civil_a1001, "", none⟩⟩,
  ⟨⟨civil_a1010, "p/1", some 0⟩, ⟨civil_a1004, "", none⟩⟩,
  ⟨⟨civil_a1010, "p/1", some 0⟩, ⟨civil_a1004_2, "", none⟩⟩,
  ⟨⟨civil_a1010, "p/2", some 1⟩, ⟨civil_a1010, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1010, "p/2", some 1⟩, ⟨civil_a1004, "", none⟩⟩,
  ⟨⟨civil_a1010, "p/2", some 1⟩, ⟨civil_a1004_2, "", none⟩⟩,
  ⟨⟨civil_a1010, "p/2", some 1⟩, ⟨civil_a1009, "", none⟩⟩,
  ⟨⟨civil_a1010, "p/2", some 1⟩, ⟨civil_a1003, "p/2", some 1⟩⟩,
  ⟨⟨civil_a1011, "p/2", some 1⟩, ⟨civil_a1011, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1013, "p/1", some 0⟩, ⟨civil_a1012, "", none⟩⟩,
  ⟨⟨civil_a1013, "p/2", some 1⟩, ⟨civil_a269, "", none⟩⟩,
  ⟨⟨civil_a1013, "p/2", some 1⟩, ⟨civil_a1013, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1019, "p/2", some 1⟩, ⟨civil_a1019, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1019, "p/3", some 2⟩, ⟨civil_a1019, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1019, "p/3", some 2⟩, ⟨civil_a1019, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1019, "p/3", some 2⟩, ⟨civil_a1026, "p/1/i/1", some 1⟩⟩,
  ⟨⟨civil_a1019, "p/3", some 2⟩, ⟨civil_a1026, "p/1/i/2", some 2⟩⟩,
  ⟨⟨civil_a1019, "p/4", some 3⟩, ⟨civil_a1019, "p/1", some 0⟩⟩
]

theorem civil_refs_025_checked : civil_refs_025.all Ref.ok = true := by decide +kernel

theorem civil_refs_025_sound : ∀ r ∈ civil_refs_025, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_025_checked

def civil_refs_026 : List Ref := [
  ⟨⟨civil_a1019, "p/4", some 3⟩, ⟨civil_a1019, "p/3", some 2⟩⟩,
  ⟨⟨civil_a1020, "p/1", some 0⟩, ⟨civil_a1019, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1021, "p/1", some 0⟩, ⟨civil_a1019, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1021, "p/1", some 0⟩, ⟨civil_a1019, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1023, "p/2", some 1⟩, ⟨civil_a24, "", none⟩⟩,
  ⟨⟨civil_a1023, "p/2", some 1⟩, ⟨civil_a26, "", none⟩⟩,
  ⟨⟨civil_a1024, "p/1", some 0⟩, ⟨civil_a1019, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1024, "p/2", some 1⟩, ⟨civil_a1024, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1026, "p/1/i/2", some 2⟩, ⟨civil_a1019, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1027, "p/1", some 0⟩, ⟨civil_a1026, "p/1/i/3", some 3⟩⟩,
  ⟨⟨civil_a1030, "p/1", some 0⟩, ⟨civil_a1019, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1030, "p/1", some 0⟩, ⟨civil_a1019, "p/3", some 2⟩⟩,
  ⟨⟨civil_a1030, "p/1", some 0⟩, ⟨civil_a1019, "p/4", some 3⟩⟩,
  ⟨⟨civil_a1030, "p/2", some 1⟩, ⟨civil_a1019, "p/3", some 2⟩⟩,
  ⟨⟨civil_a1030, "p/2", some 1⟩, ⟨civil_a1019, "p/4", some 3⟩⟩,
  ⟨⟨civil_a1032, "p/2", some 1⟩, ⟨civil_a88, "p/2", some 1⟩⟩,
  ⟨⟨civil_a1032, "p/2", some 1⟩, ⟨civil_a88, "p/3", some 2⟩⟩,
  ⟨⟨civil_a1032, "p/2", some 1⟩, ⟨civil_a89, "", none⟩⟩,
  ⟨⟨civil_a1032, "p/2", some 1⟩, ⟨civil_a1032, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1033, "p/1", some 0⟩, ⟨civil_a1032, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1034, "p/1", some 0⟩, ⟨civil_a1032, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1034, "p/2", some 1⟩, ⟨civil_a1019, "p/3", some 2⟩⟩,
  ⟨⟨civil_a1034, "p/2", some 1⟩, ⟨civil_a1019, "p/4", some 3⟩⟩,
  ⟨⟨civil_a1034, "p/2", some 1⟩, ⟨civil_a1019, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1035, "p/1", some 0⟩, ⟨civil_a1034, "", none⟩⟩,
  ⟨⟨civil_a1038, "p/1", some 0⟩, ⟨civil_a1032, "", none⟩⟩,
  ⟨⟨civil_a1038, "p/1", some 0⟩, ⟨civil_a1033, "", none⟩⟩,
  ⟨⟨civil_a1038, "p/1", some 0⟩, ⟨civil_a1036, "", none⟩⟩,
  ⟨⟨civil_a1038, "p/1", some 0⟩, ⟨civil_a1019, "p/3", some 2⟩⟩,
  ⟨⟨civil_a1038, "p/2", some 1⟩, ⟨civil_a1038, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1038, "p/2", some 1⟩, ⟨civil_a1019, "p/3", some 2⟩⟩,
  ⟨⟨civil_a1038, "p/2", some 1⟩, ⟨civil_a1019, "p/4", some 3⟩⟩
]

theorem civil_refs_026_checked : civil_refs_026.all Ref.ok = true := by decide +kernel

theorem civil_refs_026_sound : ∀ r ∈ civil_refs_026, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_026_checked

def civil_refs_027 : List Ref := [
  ⟨⟨civil_a1038, "p/3", some 2⟩, ⟨civil_a766, "", none⟩⟩,
  ⟨⟨civil_a1038, "p/3", some 2⟩, ⟨civil_a766, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1038, "p/3", some 2⟩, ⟨civil_a766, "p/2", some 1⟩⟩,
  ⟨⟨civil_a1039, "p/1", some 0⟩, ⟨civil_a1032, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1040, "p/3", some 2⟩, ⟨civil_a1022, "", none⟩⟩,
  ⟨⟨civil_a1040, "p/3", some 2⟩, ⟨civil_a1032, "", none⟩⟩,
  ⟨⟨civil_a1040, "p/3", some 2⟩, ⟨civil_a1039, "", none⟩⟩,
  ⟨⟨civil_a1040, "p/3", some 2⟩, ⟨civil_a1040, "p/2", some 1⟩⟩,
  ⟨⟨civil_a1040, "p/3", some 2⟩, ⟨civil_a1032, "", none⟩⟩,
  ⟨⟨civil_a1041, "p/1", some 0⟩, ⟨civil_a1019, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1044, "p/2", some 1⟩, ⟨civil_a1022, "", none⟩⟩,
  ⟨⟨civil_a1044, "p/2", some 1⟩, ⟨civil_a1023, "", none⟩⟩,
  ⟨⟨civil_a1044, "p/2", some 1⟩, ⟨civil_a1044, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1045, "p/2", some 1⟩, ⟨civil_a1045, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1046, "p/1", some 0⟩, ⟨civil_a1045, "", none⟩⟩,
  ⟨⟨civil_a1046, "p/2", some 1⟩, ⟨civil_a88, "p/2", some 1⟩⟩,
  ⟨⟨civil_a1046, "p/2", some 1⟩, ⟨civil_a88, "p/3", some 2⟩⟩,
  ⟨⟨civil_a1046, "p/2", some 1⟩, ⟨civil_a89, "", none⟩⟩,
  ⟨⟨civil_a1046, "p/2", some 1⟩, ⟨civil_a1046, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1047, "p/2", some 1⟩, ⟨civil_a24, "", none⟩⟩,
  ⟨⟨civil_a1047, "p/2", some 1⟩, ⟨civil_a26, "", none⟩⟩,
  ⟨⟨civil_a1048, "p/2", some 1⟩, ⟨civil_a683, "", none⟩⟩,
  ⟨⟨civil_a1048, "p/2", some 1⟩, ⟨civil_a685, "", none⟩⟩,
  ⟨⟨civil_a1048, "p/2", some 1⟩, ⟨civil_a688, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1048, "p/2", some 1⟩, ⟨civil_a688, "p/2", some 1⟩⟩,
  ⟨⟨civil_a1048, "p/2", some 1⟩, ⟨civil_a1048, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1051, "p/1", some 0⟩, ⟨civil_a1045, "", none⟩⟩,
  ⟨⟨civil_a1051, "p/1", some 0⟩, ⟨civil_a1046, "", none⟩⟩,
  ⟨⟨civil_a1051, "p/2", some 1⟩, ⟨civil_a1051, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1051, "p/3", some 2⟩, ⟨civil_a1035, "", none⟩⟩,
  ⟨⟨civil_a1051, "p/3", some 2⟩, ⟨civil_a1038, "", none⟩⟩,
  ⟨⟨civil_a1051, "p/3", some 2⟩, ⟨civil_a1051, "p/2", some 1⟩⟩
]

theorem civil_refs_027_checked : civil_refs_027.all Ref.ok = true := by decide +kernel

theorem civil_refs_027_sound : ∀ r ∈ civil_refs_027, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_027_checked

def civil_refs_028 : List Ref := [
  ⟨⟨civil_a1052, "p/1", some 0⟩, ⟨civil_a1051, "", none⟩⟩,
  ⟨⟨civil_a1052, "p/2", some 1⟩, ⟨civil_a1052, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1053, "p/1", some 0⟩, ⟨civil_a777, "", none⟩⟩,
  ⟨⟨civil_a1053, "p/2", some 1⟩, ⟨civil_a24, "", none⟩⟩,
  ⟨⟨civil_a1053, "p/2", some 1⟩, ⟨civil_a26, "", none⟩⟩,
  ⟨⟨civil_a1053, "p/2", some 1⟩, ⟨civil_a1053, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1055, "p/2", some 1⟩, ⟨civil_a1055, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1056, "p/1", some 0⟩, ⟨civil_a1053, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1056, "p/2", some 1⟩, ⟨civil_a88, "p/2", some 1⟩⟩,
  ⟨⟨civil_a1056, "p/2", some 1⟩, ⟨civil_a88, "p/3", some 2⟩⟩,
  ⟨⟨civil_a1056, "p/2", some 1⟩, ⟨civil_a89, "", none⟩⟩,
  ⟨⟨civil_a1056, "p/2", some 1⟩, ⟨civil_a1033, "", none⟩⟩,
  ⟨⟨civil_a1056, "p/2", some 1⟩, ⟨civil_a1039, "", none⟩⟩,
  ⟨⟨civil_a1056, "p/2", some 1⟩, ⟨civil_a1056, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1057, "p/1", some 0⟩, ⟨civil_a1056, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1057_2, "p/1", some 0⟩, ⟨civil_a1057, "", none⟩⟩,
  ⟨⟨civil_a1057_2, "p/2", some 1⟩, ⟨civil_a1057_2, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1057_2, "p/2", some 1⟩, ⟨civil_a1057, "", none⟩⟩,
  ⟨⟨civil_a1058, "p/1", some 0⟩, ⟨civil_a1057_2, "", none⟩⟩,
  ⟨⟨civil_a1058, "p/2", some 1⟩, ⟨civil_a1055, "p/2", some 1⟩⟩,
  ⟨⟨civil_a1058, "p/2", some 1⟩, ⟨civil_a1055, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1059, "p/1", some 0⟩, ⟨civil_a1058, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1062, "p/1", some 0⟩, ⟨civil_a5, "", none⟩⟩,
  ⟨⟨civil_a1062, "p/1", some 0⟩, ⟨civil_a10, "", none⟩⟩,
  ⟨⟨civil_a1062, "p/1", some 0⟩, ⟨civil_a13, "", none⟩⟩,
  ⟨⟨civil_a1063, "p/2", some 1⟩, ⟨civil_a1063, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1064, "p/1", some 0⟩, ⟨civil_a1000, "p/3", some 6⟩⟩,
  ⟨⟨civil_a1064, "p/1", some 0⟩, ⟨civil_a1004, "", none⟩⟩,
  ⟨⟨civil_a1066, "p/2", some 1⟩, ⟨civil_a1066, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1069, "p/2", some 1⟩, ⟨civil_a1069, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1070, "p/2", some 1⟩, ⟨civil_a1070, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1070, "p/3", some 2⟩, ⟨civil_a1063, "p/2", some 1⟩⟩
]

theorem civil_refs_028_checked : civil_refs_028.all Ref.ok = true := by decide +kernel

theorem civil_refs_028_sound : ∀ r ∈ civil_refs_028, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_028_checked

def civil_refs_029 : List Ref := [
  ⟨⟨civil_a1074, "p/2", some 1⟩, ⟨civil_a1074, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1075, "p/2", some 1⟩, ⟨civil_a1024, "p/2", some 1⟩⟩,
  ⟨⟨civil_a1077, "p/2", some 1⟩, ⟨civil_a1077, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1081, "p/1", some 0⟩, ⟨civil_a325, "", none⟩⟩,
  ⟨⟨civil_a1082, "p/2", some 1⟩, ⟨civil_a1082, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1084, "p/2", some 1⟩, ⟨civil_a1084, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1087, "p/2", some 1⟩, ⟨civil_a1087, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1091, "p/2", some 1⟩, ⟨civil_a1091, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1094, "p/1", some 0⟩, ⟨civil_a1093, "", none⟩⟩,
  ⟨⟨civil_a1100, "p/2", some 1⟩, ⟨civil_a1100, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1103, "p/2", some 1⟩, ⟨civil_a681, "", none⟩⟩,
  ⟨⟨civil_a1103, "p/2", some 1⟩, ⟨civil_a685, "", none⟩⟩,
  ⟨⟨civil_a1103, "p/2", some 1⟩, ⟨civil_a687, "", none⟩⟩,
  ⟨⟨civil_a1103, "p/2", some 1⟩, ⟨civil_a691, "", none⟩⟩,
  ⟨⟨civil_a1103, "p/2", some 1⟩, ⟨civil_a692, "", none⟩⟩,
  ⟨⟨civil_a1104, "p/2", some 1⟩, ⟨civil_a686, "p/2", some 1⟩⟩,
  ⟨⟨civil_a1104, "p/2", some 1⟩, ⟨civil_a686, "p/3", some 2⟩⟩,
  ⟨⟨civil_a1114, "p/1", some 0⟩, ⟨civil_a1113, "", none⟩⟩,
  ⟨⟨civil_a1115, "p/1", some 0⟩, ⟨civil_a1114, "", none⟩⟩,
  ⟨⟨civil_a1115, "p/2", some 1⟩, ⟨civil_a1115, "p/1", some 0⟩⟩,
  ⟨⟨civil_a1118, "p/1", some 0⟩, ⟨civil_a1001, "", none⟩⟩,
  ⟨⟨civil_a1118, "p/1", some 0⟩, ⟨civil_a1008, "", none⟩⟩,
  ⟨⟨civil_a1118, "p/1", some 0⟩, ⟨civil_a1010, "", none⟩⟩
]

theorem civil_refs_029_checked : civil_refs_029.all Ref.ok = true := by decide +kernel

theorem civil_refs_029_sound : ∀ r ∈ civil_refs_029, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound civil_refs_029_checked

end KrLaw.Generated

end

-- 원본 KrLaw/Generated/RefsArbitration.lean
-- SHA-256 3e34b7cd4f6ba55b1e4c185ed959a910f29245397e6918b10a54b1afdeebe563
section

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace KrLaw.Generated
open KrLaw.Structure

def arbitration_refs_000 : List Ref := [
  ⟨⟨arbitration_a2, "p/1", some 0⟩, ⟨arbitration_a21, "", none⟩⟩,
  ⟨⟨arbitration_a2, "p/1", some 0⟩, ⟨arbitration_a9, "", none⟩⟩,
  ⟨⟨arbitration_a2, "p/1", some 0⟩, ⟨arbitration_a10, "", none⟩⟩,
  ⟨⟨arbitration_a2, "p/1", some 0⟩, ⟨arbitration_a37, "", none⟩⟩,
  ⟨⟨arbitration_a2, "p/1", some 0⟩, ⟨arbitration_a39, "", none⟩⟩,
  ⟨⟨arbitration_a4, "p/2", some 1⟩, ⟨arbitration_a4, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a4, "p/3", some 2⟩, ⟨arbitration_a4, "p/2", some 1⟩⟩,
  ⟨⟨arbitration_a4, "p/4", some 3⟩, ⟨arbitration_a4, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a4, "p/4", some 3⟩, ⟨arbitration_a4, "p/3", some 2⟩⟩,
  ⟨⟨arbitration_a7, "p/1/i/1", some 1⟩, ⟨arbitration_a12, "p/3", some 2⟩⟩,
  ⟨⟨arbitration_a7, "p/1/i/1", some 1⟩, ⟨arbitration_a12, "p/4", some 5⟩⟩,
  ⟨⟨arbitration_a7, "p/1/i/2", some 2⟩, ⟨arbitration_a14, "p/3", some 2⟩⟩,
  ⟨⟨arbitration_a7, "p/1/i/3", some 3⟩, ⟨arbitration_a15, "p/2", some 1⟩⟩,
  ⟨⟨arbitration_a7, "p/1/i/4", some 4⟩, ⟨arbitration_a17, "p/6", some 5⟩⟩,
  ⟨⟨arbitration_a7, "p/1/i/4_2", some 5⟩, ⟨arbitration_a18_7, "", none⟩⟩,
  ⟨⟨arbitration_a7, "p/1/i/5", some 6⟩, ⟨arbitration_a27, "p/3", some 2⟩⟩,
  ⟨⟨arbitration_a7, "p/2", some 7⟩, ⟨arbitration_a28, "", none⟩⟩,
  ⟨⟨arbitration_a7, "p/3/i/1", some 9⟩, ⟨arbitration_a32, "p/4", some 3⟩⟩,
  ⟨⟨arbitration_a7, "p/3/i/2", some 10⟩, ⟨arbitration_a36, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a7, "p/4", some 11⟩, ⟨arbitration_a37, "", none⟩⟩,
  ⟨⟨arbitration_a7, "p/4", some 11⟩, ⟨arbitration_a39, "", none⟩⟩,
  ⟨⟨arbitration_a9, "p/2", some 1⟩, ⟨arbitration_a9, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a9, "p/3", some 2⟩, ⟨arbitration_a9, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a11, "p/2", some 1⟩, ⟨arbitration_a11, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a12, "p/3", some 2⟩, ⟨arbitration_a12, "p/2", some 1⟩⟩,
  ⟨⟨arbitration_a12, "p/4", some 5⟩, ⟨arbitration_a12, "p/2", some 1⟩⟩,
  ⟨⟨arbitration_a12, "p/5", some 9⟩, ⟨arbitration_a12, "p/3", some 2⟩⟩,
  ⟨⟨arbitration_a12, "p/5", some 9⟩, ⟨arbitration_a12, "p/4", some 5⟩⟩,
  ⟨⟨arbitration_a13, "p/2", some 1⟩, ⟨arbitration_a13, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a14, "p/2", some 1⟩, ⟨arbitration_a14, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a14, "p/2", some 1⟩, ⟨arbitration_a13, "p/2", some 1⟩⟩,
  ⟨⟨arbitration_a14, "p/3", some 2⟩, ⟨arbitration_a14, "p/1", some 0⟩⟩
]

theorem arbitration_refs_000_checked : arbitration_refs_000.all Ref.ok = true := by decide +kernel

theorem arbitration_refs_000_sound : ∀ r ∈ arbitration_refs_000, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound arbitration_refs_000_checked

def arbitration_refs_001 : List Ref := [
  ⟨⟨arbitration_a14, "p/3", some 2⟩, ⟨arbitration_a14, "p/2", some 1⟩⟩,
  ⟨⟨arbitration_a14, "p/4", some 3⟩, ⟨arbitration_a14, "p/3", some 2⟩⟩,
  ⟨⟨arbitration_a15, "p/2", some 1⟩, ⟨arbitration_a15, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a15, "p/3", some 2⟩, ⟨arbitration_a15, "p/2", some 1⟩⟩,
  ⟨⟨arbitration_a17, "p/4", some 3⟩, ⟨arbitration_a17, "p/2", some 1⟩⟩,
  ⟨⟨arbitration_a17, "p/4", some 3⟩, ⟨arbitration_a17, "p/3", some 2⟩⟩,
  ⟨⟨arbitration_a17, "p/5", some 4⟩, ⟨arbitration_a17, "p/2", some 1⟩⟩,
  ⟨⟨arbitration_a17, "p/5", some 4⟩, ⟨arbitration_a17, "p/3", some 2⟩⟩,
  ⟨⟨arbitration_a17, "p/6", some 5⟩, ⟨arbitration_a17, "p/5", some 4⟩⟩,
  ⟨⟨arbitration_a17, "p/7", some 6⟩, ⟨arbitration_a17, "p/6", some 5⟩⟩,
  ⟨⟨arbitration_a17, "p/8", some 7⟩, ⟨arbitration_a17, "p/6", some 5⟩⟩,
  ⟨⟨arbitration_a17, "p/9", some 8⟩, ⟨arbitration_a17, "p/6", some 5⟩⟩,
  ⟨⟨arbitration_a17, "p/9", some 8⟩, ⟨arbitration_a16, "", none⟩⟩,
  ⟨⟨arbitration_a18, "p/2", some 1⟩, ⟨arbitration_a18, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a18_2, "p/1", some 0⟩, ⟨arbitration_a18, "p/2/i/1", some 2⟩⟩,
  ⟨⟨arbitration_a18_2, "p/1", some 0⟩, ⟨arbitration_a18, "p/2/i/3", some 4⟩⟩,
  ⟨⟨arbitration_a18_2, "p/2", some 3⟩, ⟨arbitration_a18, "p/2/i/4", some 5⟩⟩,
  ⟨⟨arbitration_a18_2, "p/2", some 3⟩, ⟨arbitration_a18, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a18_6, "p/2", some 1⟩, ⟨arbitration_a18_6, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a18_8, "p/1/i/1/m/가/s/1", some 3⟩, ⟨arbitration_a36, "p/2/i/1/m/가", some 3⟩⟩,
  ⟨⟨arbitration_a18_8, "p/1/i/1/m/가/s/1", some 3⟩, ⟨arbitration_a36, "p/2/i/1/m/라", some 6⟩⟩,
  ⟨⟨arbitration_a18_8, "p/1/i/2/m/나", some 10⟩, ⟨arbitration_a36, "p/2/i/2/m/가", some 8⟩⟩,
  ⟨⟨arbitration_a18_8, "p/1/i/2/m/나", some 10⟩, ⟨arbitration_a36, "p/2/i/2/m/나", some 9⟩⟩,
  ⟨⟨arbitration_a18_8, "p/2", some 11⟩, ⟨arbitration_a18_7, "", none⟩⟩,
  ⟨⟨arbitration_a18_8, "p/3", some 12⟩, ⟨arbitration_a18_8, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a20, "p/2", some 1⟩, ⟨arbitration_a20, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a21, "p/2", some 1⟩, ⟨arbitration_a21, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a21, "p/3", some 2⟩, ⟨arbitration_a21, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a21, "p/3", some 2⟩, ⟨arbitration_a21, "p/2", some 1⟩⟩,
  ⟨⟨arbitration_a22, "p/2", some 1⟩, ⟨arbitration_a22, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a23, "p/2", some 1⟩, ⟨arbitration_a23, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a23, "p/3", some 2⟩, ⟨arbitration_a23, "p/1", some 0⟩⟩
]

theorem arbitration_refs_001_checked : arbitration_refs_001.all Ref.ok = true := by decide +kernel

theorem arbitration_refs_001_sound : ∀ r ∈ arbitration_refs_001, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound arbitration_refs_001_checked

def arbitration_refs_002 : List Ref := [
  ⟨⟨arbitration_a26, "p/1", some 0⟩, ⟨arbitration_a24, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a26, "p/2", some 1⟩, ⟨arbitration_a24, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a26, "p/4", some 3⟩, ⟨arbitration_a26, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a26, "p/4", some 3⟩, ⟨arbitration_a26, "p/3", some 2⟩⟩,
  ⟨⟨arbitration_a27, "p/3", some 2⟩, ⟨arbitration_a13, "", none⟩⟩,
  ⟨⟨arbitration_a27, "p/3", some 2⟩, ⟨arbitration_a14, "", none⟩⟩,
  ⟨⟨arbitration_a28, "p/3", some 2⟩, ⟨arbitration_a28, "p/2", some 1⟩⟩,
  ⟨⟨arbitration_a28, "p/4", some 3⟩, ⟨arbitration_a28, "p/2", some 1⟩⟩,
  ⟨⟨arbitration_a29, "p/2", some 1⟩, ⟨arbitration_a29, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a31, "p/2", some 1⟩, ⟨arbitration_a31, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a31, "p/2", some 1⟩, ⟨arbitration_a32, "", none⟩⟩,
  ⟨⟨arbitration_a32, "p/2", some 1⟩, ⟨arbitration_a31, "", none⟩⟩,
  ⟨⟨arbitration_a32, "p/4", some 3⟩, ⟨arbitration_a32, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a32, "p/4", some 3⟩, ⟨arbitration_a32, "p/3", some 2⟩⟩,
  ⟨⟨arbitration_a32, "p/4", some 3⟩, ⟨arbitration_a4, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a32, "p/4", some 3⟩, ⟨arbitration_a4, "p/3", some 2⟩⟩,
  ⟨⟨arbitration_a33, "p/1", some 0⟩, ⟨arbitration_a33, "p/2", some 1⟩⟩,
  ⟨⟨arbitration_a33, "p/3", some 5⟩, ⟨arbitration_a34, "", none⟩⟩,
  ⟨⟨arbitration_a34, "p/2", some 4⟩, ⟨arbitration_a34, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a34, "p/3", some 5⟩, ⟨arbitration_a34, "p/1/i/1", some 1⟩⟩,
  ⟨⟨arbitration_a34, "p/3", some 5⟩, ⟨arbitration_a34, "p/1/i/2", some 2⟩⟩,
  ⟨⟨arbitration_a34, "p/3", some 5⟩, ⟨arbitration_a34, "p/1/i/3", some 3⟩⟩,
  ⟨⟨arbitration_a34, "p/3", some 5⟩, ⟨arbitration_a34, "p/1/i/2", some 2⟩⟩,
  ⟨⟨arbitration_a34, "p/4", some 6⟩, ⟨arbitration_a34, "p/1/i/1", some 1⟩⟩,
  ⟨⟨arbitration_a34, "p/5", some 7⟩, ⟨arbitration_a34, "p/3", some 5⟩⟩,
  ⟨⟨arbitration_a34, "p/6", some 8⟩, ⟨arbitration_a32, "", none⟩⟩,
  ⟨⟨arbitration_a35, "p/1", some 0⟩, ⟨arbitration_a38, "", none⟩⟩,
  ⟨⟨arbitration_a36, "p/3", some 10⟩, ⟨arbitration_a34, "", none⟩⟩,
  ⟨⟨arbitration_a37, "p/1", some 0⟩, ⟨arbitration_a38, "", none⟩⟩,
  ⟨⟨arbitration_a37, "p/1", some 0⟩, ⟨arbitration_a39, "", none⟩⟩,
  ⟨⟨arbitration_a37, "p/4", some 5⟩, ⟨arbitration_a37, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a37, "p/4", some 5⟩, ⟨arbitration_a37, "p/2", some 1⟩⟩
]

theorem arbitration_refs_002_checked : arbitration_refs_002.all Ref.ok = true := by decide +kernel

theorem arbitration_refs_002_sound : ∀ r ∈ arbitration_refs_002, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound arbitration_refs_002_checked

def arbitration_refs_003 : List Ref := [
  ⟨⟨arbitration_a37, "p/5", some 6⟩, ⟨arbitration_a37, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a37, "p/5", some 6⟩, ⟨arbitration_a37, "p/2", some 1⟩⟩,
  ⟨⟨arbitration_a37, "p/6", some 7⟩, ⟨arbitration_a37, "p/1", some 0⟩⟩,
  ⟨⟨arbitration_a37, "p/6", some 7⟩, ⟨arbitration_a37, "p/2", some 1⟩⟩,
  ⟨⟨arbitration_a37, "p/7", some 8⟩, ⟨arbitration_a37, "p/6", some 7⟩⟩,
  ⟨⟨arbitration_a37, "p/8", some 9⟩, ⟨arbitration_a37, "p/7", some 8⟩⟩,
  ⟨⟨arbitration_a38, "p/1/i/1/m/가", some 2⟩, ⟨arbitration_a36, "p/2/i/1", some 2⟩⟩,
  ⟨⟨arbitration_a38, "p/1/i/2", some 6⟩, ⟨arbitration_a36, "p/2/i/2", some 7⟩⟩,
  ⟨⟨arbitration_a41, "p/1", some 0⟩, ⟨arbitration_a40, "", none⟩⟩
]

theorem arbitration_refs_003_checked : arbitration_refs_003.all Ref.ok = true := by decide +kernel

theorem arbitration_refs_003_sound : ∀ r ∈ arbitration_refs_003, r.src.sec.has r.src.path = true ∧ r.dst.sec.live r.dst.path = true := Ref.all_sound arbitration_refs_003_checked

end KrLaw.Generated

end

-- 원본 KrLaw/Generated.lean
-- SHA-256 0686ffca948b2b3be3b83dcc58ad01e890b88b490a7339cebb50ff149bb636e7
section

end

-- 원본 KrLaw/Kernel/Model.lean
-- SHA-256 52b250559d53f39f5237cd6661d2757a58626e04e639d4afb0e2f7721b5494a0
section

/-!
# 한국법 연구용 의미 모델의 공통 정의

이 파일의 정리는 아래 정의의 수학적 성질만 증명한다. 법문을 코드로 옮긴
해석의 정당성이나 입력 사실의 진실성은 Lean 커널이 검증하지 않는다.
미확인 자료를 `false`로 바꾸지 않도록 불명확한 결과를 별도로 표현한다.
-/

namespace KrLaw.Kernel.Model

inductive Finding where
  | established
  | refuted
  | unresolved
  deriving DecidableEq, Repr

/-- `false`는 자료 누락이 아니라, 완결된 입력에서의 부정 결과다. -/
def assess (inputsComplete condition : Bool) : Finding :=
  if inputsComplete then
    if condition then .established else .refuted
  else .unresolved

theorem incomplete_is_unresolved (condition : Bool) :
    assess false condition = .unresolved := by rfl

theorem complete_true_is_established :
    assess true true = .established := by rfl

theorem complete_false_is_refuted :
    assess true false = .refuted := by rfl

theorem unresolved_is_not_refuted :
    Finding.unresolved ≠ Finding.refuted := by decide

/-- 과반수. 나눗셈과 부동소수점 반올림을 사용하지 않는다. -/
def strictMajority (whole selected : Nat) : Bool :=
  decide (whole < 2 * selected)

/-- 3분의 2 이상. 경계값의 등호를 보존한다. -/
def atLeastTwoThirds (whole selected : Nat) : Bool :=
  decide (2 * whole ≤ 3 * selected)

theorem strictMajority_iff (whole selected : Nat) :
    strictMajority whole selected = true ↔ whole < 2 * selected := by
  simp [strictMajority]

theorem atLeastTwoThirds_iff (whole selected : Nat) :
    atLeastTwoThirds whole selected = true ↔ 2 * whole ≤ 3 * selected := by
  simp [atLeastTwoThirds]

theorem exactly_half_is_not_majority (n : Nat) :
    strictMajority (2 * n) n = false := by
  simp [strictMajority]

theorem exactly_two_thirds_is_included (n : Nat) :
    atLeastTwoThirds (3 * n) (2 * n) = true := by
  simp [atLeastTwoThirds]
  omega

end KrLaw.Kernel.Model

end

-- 원본 KrLaw/Rules/Capacity.lean
-- SHA-256 c1657602c7ced7b050292dbdae6d4901c50e516b52207429ada5bd9ae54fd1a2
section

/-!
# 민법상 미성년을 이유로 한 취소사유의 한정 모델

출처: 국가법령정보센터 민법 [시행 2026. 3. 17.]
https://www.law.go.kr/법령/민법
제4조, 제5조, 제6조, 제7조, 제8조, 제17조, 제826조의2.

대상은 일반 재산상 법률행위에 관한 제5조의 취소사유다. `true`는 자동 무효나
취소의 완료가 아니며, `false`도 계약 전체의 유효성을 뜻하지 않는다.
의사능력, 성년후견, 다른 무효·취소사유, 추인, 취소권자·기간·행사방법은
판정하지 않는다. 해당 시점의 동의·허락과 제8조 제2항의 대항 가능성은
`...Effective` 입력의 법률검토가 끝났다는 가정이다. 혼인의 성년의제 및
제17조의 속임수도 단순 사실검색으로 추론하지 않고 확정된 법적 평가를 입력한다.

나이는 해당 행위 당시의 민법상 만 나이이며 생년월일 계산은 이 모델 밖이다.
모든 Bool은 완결된 입력 사실이다. 자료가 없으면 `inputsComplete = false`로 둔다.
구조체 기본값은 아래 합성 예시를 간결하게 쓰기 위한 설정이다. 실제 자료용
어댑터는 모든 입력의 근거를 확인하기 전에는 `inputsComplete = true`로 두어서는 안 된다.
-/

namespace KrLaw.Rules.Capacity

open KrLaw.Kernel.Model

structure Inputs where
  ageCompleted : Nat
  deemedAdultByMarriage : Bool := false
  representativeConsentEffective : Bool := false
  onlyAcquiresRights : Bool := false
  onlyRelievedOfObligations : Bool := false
  withinPermittedDisposal : Bool := false
  specificBusinessPermissionEffective : Bool := false
  withinThatBusiness : Bool := false
  deceitBarsMinorityCancellation : Bool := false
  inputsComplete : Bool := true
  ordinaryPropertyActInScope : Bool := true
  deriving Repr

def adultByAge (x : Inputs) : Bool := decide (19 ≤ x.ageCompleted)

def businessException (x : Inputs) : Bool :=
  x.specificBusinessPermissionEffective && x.withinThatBusiness

/-- 열거한 예외를 반영한 제5조 한정 모델의 취소사유 후보. -/
def modeledMinorityCancellationGround (x : Inputs) : Bool :=
  !adultByAge x &&
  !x.deemedAdultByMarriage &&
  !x.representativeConsentEffective &&
  !x.onlyAcquiresRights &&
  !x.onlyRelievedOfObligations &&
  !x.withinPermittedDisposal &&
  !businessException x &&
  !x.deceitBarsMinorityCancellation

def assessMinorityCancellationGround (x : Inputs) : Finding :=
  assess (x.inputsComplete && x.ordinaryPropertyActInScope)
    (modeledMinorityCancellationGround x)

/-- 비교용 오류 모델: 예외와 동의를 모두 누락한다. -/
def naiveUnder19Ground (x : Inputs) : Bool := decide (x.ageCompleted < 19)

theorem adult_has_no_modeled_minority_ground (x : Inputs)
    (h : 19 ≤ x.ageCompleted) :
    modeledMinorityCancellationGround x = false := by
  simp [modeledMinorityCancellationGround, adultByAge, h]

theorem consent_removes_modeled_ground (x : Inputs)
    (h : x.representativeConsentEffective = true) :
    modeledMinorityCancellationGround x = false := by
  simp [modeledMinorityCancellationGround, h]

theorem rights_only_removes_modeled_ground (x : Inputs)
    (h : x.onlyAcquiresRights = true) :
    modeledMinorityCancellationGround x = false := by
  simp [modeledMinorityCancellationGround, h]

theorem release_only_removes_modeled_ground (x : Inputs)
    (h : x.onlyRelievedOfObligations = true) :
    modeledMinorityCancellationGround x = false := by
  simp [modeledMinorityCancellationGround, h]

theorem permitted_disposal_removes_modeled_ground (x : Inputs)
    (h : x.withinPermittedDisposal = true) :
    modeledMinorityCancellationGround x = false := by
  simp [modeledMinorityCancellationGround, h]

theorem permitted_business_removes_modeled_ground (x : Inputs)
    (hp : x.specificBusinessPermissionEffective = true)
    (hs : x.withinThatBusiness = true) :
    modeledMinorityCancellationGround x = false := by
  simp [modeledMinorityCancellationGround, businessException, hp, hs]

theorem business_permission_is_scoped (x : Inputs)
    (h : x.withinThatBusiness = false) :
    businessException x = false := by
  simp [businessException, h]

theorem marriage_deeming_removes_modeled_ground (x : Inputs)
    (h : x.deemedAdultByMarriage = true) :
    modeledMinorityCancellationGround x = false := by
  simp [modeledMinorityCancellationGround, h]

theorem statutory_deceit_bar_removes_modeled_ground (x : Inputs)
    (h : x.deceitBarsMinorityCancellation = true) :
    modeledMinorityCancellationGround x = false := by
  simp [modeledMinorityCancellationGround, h]

theorem missing_facts_are_not_a_negative_judgment (x : Inputs)
    (h : x.inputsComplete = false) :
    assessMinorityCancellationGround x = .unresolved := by
  simp [assessMinorityCancellationGround, assess, h]

theorem out_of_scope_is_unresolved (x : Inputs)
    (h : x.ordinaryPropertyActInScope = false) :
    assessMinorityCancellationGround x = .unresolved := by
  simp [assessMinorityCancellationGround, assess, h]

theorem modeled_ground_requires_under19 (x : Inputs)
    (h : modeledMinorityCancellationGround x = true) : x.ageCompleted < 19 := by
  by_cases ha : 19 ≤ x.ageCompleted
  · have hf := adult_has_no_modeled_minority_ground x ha
    simp [hf] at h
  · omega

def ordinaryEighteen : Inputs := { ageCompleted := 18 }
def consentWitness : Inputs :=
  { ordinaryEighteen with representativeConsentEffective := true }
def rightsWitness : Inputs :=
  { ordinaryEighteen with onlyAcquiresRights := true }
def releaseWitness : Inputs :=
  { ordinaryEighteen with onlyRelievedOfObligations := true }
def disposalWitness : Inputs :=
  { ordinaryEighteen with withinPermittedDisposal := true }
def businessWitness : Inputs :=
  { ordinaryEighteen with
    specificBusinessPermissionEffective := true, withinThatBusiness := true }
def outsideBusinessWitness : Inputs :=
  { ordinaryEighteen with specificBusinessPermissionEffective := true }
def marriedWitness : Inputs :=
  { ordinaryEighteen with deemedAdultByMarriage := true }
def deceitWitness : Inputs :=
  { ordinaryEighteen with deceitBarsMinorityCancellation := true }

theorem eighteen_ordinary_is_candidate :
    modeledMinorityCancellationGround ordinaryEighteen = true := by decide

theorem nineteenth_birthday_boundary :
    modeledMinorityCancellationGround { ageCompleted := 19 } = false := by decide

theorem consent_counterexample :
    naiveUnder19Ground consentWitness = true ∧
    modeledMinorityCancellationGround consentWitness = false := by decide

theorem rights_counterexample :
    naiveUnder19Ground rightsWitness = true ∧
    modeledMinorityCancellationGround rightsWitness = false := by decide

theorem release_counterexample :
    naiveUnder19Ground releaseWitness = true ∧
    modeledMinorityCancellationGround releaseWitness = false := by decide

theorem disposal_counterexample :
    naiveUnder19Ground disposalWitness = true ∧
    modeledMinorityCancellationGround disposalWitness = false := by decide

theorem business_counterexample :
    naiveUnder19Ground businessWitness = true ∧
    modeledMinorityCancellationGround businessWitness = false := by decide

theorem business_scope_boundary :
    modeledMinorityCancellationGround businessWitness = false ∧
    modeledMinorityCancellationGround outsideBusinessWitness = true := by decide

theorem marriage_counterexample :
    naiveUnder19Ground marriedWitness = true ∧
    modeledMinorityCancellationGround marriedWitness = false := by decide

theorem deceit_counterexample :
    naiveUnder19Ground deceitWitness = true ∧
    modeledMinorityCancellationGround deceitWitness = false := by decide

theorem not_all_under19_acts_have_modeled_ground :
    ¬ (∀ x : Inputs, naiveUnder19Ground x = true →
      modeledMinorityCancellationGround x = true) := by
  intro h
  have hc := h consentWitness consent_counterexample.1
  simp [consent_counterexample.2] at hc

end KrLaw.Rules.Capacity

end

-- 원본 KrLaw/Rules/Arbitration.lean
-- SHA-256 ebbeece951e79b175acf95dafa6d152f3f13ab138b8e1dac2f0b3dc019b5466e
section

/-!
# 중재법 제8조의 방식과 존재의제: 서로 다른 법문상 경로

출처: 국가법령정보센터 중재법 [시행 2025. 10. 1.]
https://www.law.go.kr/법령/중재법
제2조 제1항, 제8조 제2항·제3항·제4항.

제8조 제3항의 서면의제와 제4항의 중재합의 존재의제를 별도로 표현한다.
`recognizedArticle8Route`는 열거한 방식 중 하나가 확보되었다는 연구용 요약이다.
중재합의의 모든 유효요건을 판정하는 함수가 아니며, 그 부정값도 무효 판정이
아니다. 합의 성립에 관한 독립 증거, 다른 유효요건과 서명 유무를 별도 입력으로
둔다. 특히 제3항 제3호에 독립적인 서명 또는 명시적 승낙을 추가 요건으로
강제하지 않는다. 그 법문상 요건은 교환된 신청서·답변서에서의 주장과 비다툼이다.

내용기록과 전자의사표시에 사용된 "중재합의"라는 법적 평가는 입력 가정이다.
단순히 종이에 "중재"라는 단어가 있다는 사실로부터 그 평가를 추론하지 않는다.
다른 유효요건(중재가능성, 당사자 능력, 대리권, 강행규정 등)은 이 파일 밖이다.
한국을 중재지로 하는 현행법 적용범위를 가정한다. 오래된 절차의 경과규정은 제외한다.
구조체 기본값은 합성 예시용이다. 실제 자료의 누락 필드를 기본값으로 보충하여
완결된 사실로 취급해서는 안 되며, 미확인 입력은 `inputsComplete = false`로 처리한다.
-/

namespace KrLaw.Rules.Arbitration

open KrLaw.Kernel.Model

structure Inputs where
  directWrittenAgreement : Bool := false
  agreementContentRecorded : Bool := false
  electronicCommunicationsExchanged : Bool := false
  electronicContainsAgreement : Bool := false
  electronicContentAccessible : Bool := false
  pleadingsExchanged : Bool := false
  agreementAssertedInPleading : Bool := false
  otherPartyDoesNotDisputeAssertion : Bool := false
  contractRefersToClauseDocument : Bool := false
  clauseMadePartOfContract : Bool := false
  agreementIndependentlyEstablished : Bool := false
  otherValidityRequirementsSatisfied : Bool := false
  signaturesPresent : Bool := false
  inputsComplete : Bool := true
  domesticSeatAndCurrentLawInScope : Bool := true
  deriving Repr

def recordedRoute (x : Inputs) : Bool := x.agreementContentRecorded

def electronicRoute (x : Inputs) : Bool :=
  x.electronicCommunicationsExchanged &&
  x.electronicContainsAgreement &&
  x.electronicContentAccessible

def pleadingsRoute (x : Inputs) : Bool :=
  x.pleadingsExchanged &&
  x.agreementAssertedInPleading &&
  x.otherPartyDoesNotDisputeAssertion

def deemedWrittenUnderArticle83 (x : Inputs) : Bool :=
  recordedRoute x || electronicRoute x || pleadingsRoute x

def writtenFormRoute (x : Inputs) : Bool :=
  x.directWrittenAgreement || deemedWrittenUnderArticle83 x

def deemedExistenceUnderArticle84 (x : Inputs) : Bool :=
  x.contractRefersToClauseDocument && x.clauseMadePartOfContract

/-- 대안적 법문상 경로의 연구용 요약. 전반적 유효성 판정이 아니다. -/
def recognizedArticle8Route (x : Inputs) : Bool :=
  writtenFormRoute x || deemedExistenceUnderArticle84 x

def assessRecognizedRoute (x : Inputs) : Finding :=
  assess (x.inputsComplete && x.domesticSeatAndCurrentLawInScope)
    (recognizedArticle8Route x)

/-- 비교용 오류 모델: 서명이 있어야만 방식 경로가 인정된다고 오해한다. -/
def naiveSignatureOnlyRoute (x : Inputs) : Bool := x.signaturesPresent

theorem recorded_content_is_sufficient_for_article83 (x : Inputs)
    (h : x.agreementContentRecorded = true) :
    deemedWrittenUnderArticle83 x = true := by
  simp [deemedWrittenUnderArticle83, recordedRoute, h]

theorem exchanged_accessible_electronics_are_sufficient (x : Inputs)
    (he : x.electronicCommunicationsExchanged = true)
    (ha : x.electronicContainsAgreement = true)
    (hc : x.electronicContentAccessible = true) :
    deemedWrittenUnderArticle83 x = true := by
  simp [deemedWrittenUnderArticle83, electronicRoute, he, ha, hc]

theorem inaccessible_content_has_no_electronic_route (x : Inputs)
    (h : x.electronicContentAccessible = false) :
    electronicRoute x = false := by
  simp [electronicRoute, h]

theorem unexchanged_electronics_have_no_electronic_route (x : Inputs)
    (h : x.electronicCommunicationsExchanged = false) :
    electronicRoute x = false := by
  simp [electronicRoute, h]

theorem exchanged_uncontested_pleadings_are_sufficient (x : Inputs)
    (he : x.pleadingsExchanged = true)
    (ha : x.agreementAssertedInPleading = true)
    (hn : x.otherPartyDoesNotDisputeAssertion = true) :
    deemedWrittenUnderArticle83 x = true := by
  simp [deemedWrittenUnderArticle83, pleadingsRoute, he, ha, hn]

theorem silence_without_exchanged_pleadings_is_insufficient (x : Inputs)
    (h : x.pleadingsExchanged = false) :
    pleadingsRoute x = false := by
  simp [pleadingsRoute, h]

theorem silence_without_an_assertion_is_insufficient (x : Inputs)
    (h : x.agreementAssertedInPleading = false) :
    pleadingsRoute x = false := by
  simp [pleadingsRoute, h]

theorem contested_assertion_has_no_pleadings_route (x : Inputs)
    (h : x.otherPartyDoesNotDisputeAssertion = false) :
    pleadingsRoute x = false := by
  simp [pleadingsRoute, h]

theorem incorporated_reference_deems_existence (x : Inputs)
    (hr : x.contractRefersToClauseDocument = true)
    (hi : x.clauseMadePartOfContract = true) :
    deemedExistenceUnderArticle84 x = true := by
  simp [deemedExistenceUnderArticle84, hr, hi]

theorem reference_without_incorporation_is_insufficient (x : Inputs)
    (h : x.clauseMadePartOfContract = false) :
    deemedExistenceUnderArticle84 x = false := by
  simp [deemedExistenceUnderArticle84, h]

theorem reference_route_is_preserved_in_summary (x : Inputs)
    (h : deemedExistenceUnderArticle84 x = true) :
    recognizedArticle8Route x = true := by
  simp [recognizedArticle8Route, h]

theorem writing_route_is_preserved_in_summary (x : Inputs)
    (h : writtenFormRoute x = true) :
    recognizedArticle8Route x = true := by
  simp [recognizedArticle8Route, h]

theorem signatures_do_not_change_the_modeled_routes (x : Inputs) :
    recognizedArticle8Route { x with signaturesPresent := true } =
    recognizedArticle8Route { x with signaturesPresent := false } := by
  rfl

theorem incomplete_inputs_are_unresolved (x : Inputs)
    (h : x.inputsComplete = false) :
    assessRecognizedRoute x = .unresolved := by
  simp [assessRecognizedRoute, assess, h]

theorem out_of_scope_is_unresolved (x : Inputs)
    (h : x.domesticSeatAndCurrentLawInScope = false) :
    assessRecognizedRoute x = .unresolved := by
  simp [assessRecognizedRoute, assess, h]

def recordedUnsignedWitness : Inputs :=
  { agreementContentRecorded := true
    agreementIndependentlyEstablished := true
    otherValidityRequirementsSatisfied := true }

def accessibleElectronicWitness : Inputs :=
  { electronicCommunicationsExchanged := true
    electronicContainsAgreement := true
    electronicContentAccessible := true
    agreementIndependentlyEstablished := true
    otherValidityRequirementsSatisfied := true }

def inaccessibleElectronicWitness : Inputs :=
  { accessibleElectronicWitness with electronicContentAccessible := false }

def pleadingsWitness : Inputs :=
  { pleadingsExchanged := true
    agreementAssertedInPleading := true
    otherPartyDoesNotDisputeAssertion := true }

def ordinarySilenceWitness : Inputs :=
  { otherPartyDoesNotDisputeAssertion := true }

def referenceWitness : Inputs :=
  { contractRefersToClauseDocument := true
    clauseMadePartOfContract := true }

def bareReferenceWitness : Inputs :=
  { contractRefersToClauseDocument := true }

theorem unsigned_recorded_counterexample :
    naiveSignatureOnlyRoute recordedUnsignedWitness = false ∧
    recognizedArticle8Route recordedUnsignedWitness = true := by decide

theorem unsigned_electronic_counterexample :
    naiveSignatureOnlyRoute accessibleElectronicWitness = false ∧
    recognizedArticle8Route accessibleElectronicWitness = true := by decide

theorem electronic_accessibility_boundary :
    electronicRoute accessibleElectronicWitness = true ∧
    electronicRoute inaccessibleElectronicWitness = false := by decide

theorem pleadings_versus_ordinary_silence :
    pleadingsRoute pleadingsWitness = true ∧
    pleadingsRoute ordinarySilenceWitness = false := by decide

theorem incorporated_versus_bare_reference :
    deemedExistenceUnderArticle84 referenceWitness = true ∧
    deemedExistenceUnderArticle84 bareReferenceWitness = false := by decide

theorem form_does_not_establish_other_validity_requirements :
    ∃ x : Inputs, recognizedArticle8Route x = true ∧
      x.otherValidityRequirementsSatisfied = false := by
  exact ⟨{ recordedUnsignedWitness with otherValidityRequirementsSatisfied := false },
    by decide⟩

theorem a_signature_is_not_sufficient_for_a_modeled_route :
    ∃ x : Inputs, x.signaturesPresent = true ∧ recognizedArticle8Route x = false := by
  exact ⟨{ signaturesPresent := true }, by decide⟩

theorem not_every_recognized_route_requires_a_signature :
    ¬ (∀ x : Inputs, recognizedArticle8Route x = true →
      x.signaturesPresent = true) := by
  intro h
  have hc := h recordedUnsignedWitness unsigned_recorded_counterexample.2
  contradiction

end KrLaw.Rules.Arbitration

end

-- 원본 KrLaw/Rules/Constitution.lean
-- SHA-256 5398f5fddc6afd994b0b2064f546468953a582efb7b57821eded8119cd11f233
section

/-!
# 헌법 제49조와 제128조부터 제130조의 의결·절차 요건

출처: 국가법령정보센터 대한민국헌법 [시행 1988. 2. 25.]
https://www.law.go.kr/법령/대한민국헌법

재적의원 수는 입력값이다. 아래 300명은 반례를 위한 예시일 뿐 상수가 아니다.
제49조는 특별규정이 없는 일반 의결에만 적용한다. 국회 일반 의결 통과와
법률의 공포·시행은 다르며 이 파일은 일반 법률의 최종 효력을 판단하지 않는다.
개헌 국회의결, 국민투표와 제안·공고·기간 요건을 구분한다.

`days...`는 법적 기간 계산을 마친 정수 입력이다. 날짜 초일·말일 계산,
국민투표의 집계 적법성, 선거권자 명부와 개헌의 실체적 한계는 별도 검토사항이다.
`proceduralFactsEstablished`와 `proposalCompliesWithArticle128`은 그 사실·법률평가를
입력하는 경계다. 정수 비교가 현실의 투표·절차 사실까지 증명하지는 않는다.
후자는 제128조 제1항의 제안요건에 관한 확정 입력이다. 제128조 제2항의 현직
대통령에 대한 효력제한은 개헌안 자체의 무효와 구별되며 이 모델 밖의 효력범위다.
제130조 제3항의 확정과 대통령의 즉시 공포 의무는 구분한다.
-/

namespace KrLaw.Rules.Constitution

open KrLaw.Kernel.Model

structure AssemblyVote where
  totalMembers : Nat
  presentMembers : Nat
  yesVotes : Nat
  deriving Repr

def assemblyCountsWellFormed (v : AssemblyVote) : Bool :=
  decide (0 < v.totalMembers ∧ v.yesVotes ≤ v.presentMembers ∧
    v.presentMembers ≤ v.totalMembers)

/-- 제49조의 수적 조건만. 특별규정 적용 여부는 다음 함수에서 다룬다. -/
def article49Arithmetic (v : AssemblyVote) : Bool :=
  assemblyCountsWellFormed v &&
  strictMajority v.totalMembers v.presentMembers &&
  strictMajority v.presentMembers v.yesVotes

def ordinaryResolution (v : AssemblyVote) (noSpecialRuleApplies : Bool) : Bool :=
  noSpecialRuleApplies && article49Arithmetic v

/-- 제130조 제1항의 찬성수 조건. 기간 등은 AmendmentProcess에서 별도 처리한다. -/
def amendmentAssemblyVote (v : AssemblyVote) : Bool :=
  assemblyCountsWellFormed v && atLeastTwoThirds v.totalMembers v.yesVotes

structure ReferendumVote where
  eligibleVoters : Nat
  actualVoters : Nat
  yesVotes : Nat
  deriving Repr

def referendumCountsWellFormed (r : ReferendumVote) : Bool :=
  decide (0 < r.eligibleVoters ∧ r.yesVotes ≤ r.actualVoters ∧
    r.actualVoters ≤ r.eligibleVoters)

def amendmentReferendum (r : ReferendumVote) : Bool :=
  referendumCountsWellFormed r &&
  strictMajority r.eligibleVoters r.actualVoters &&
  strictMajority r.actualVoters r.yesVotes

structure AmendmentProcess where
  assembly : AssemblyVote
  referendum : ReferendumVote
  proposalCompliesWithArticle128 : Bool
  publicationDays : Nat
  daysFromPublicationToAssembly : Nat
  daysFromAssemblyToReferendum : Nat
  proceduralFactsEstablished : Bool
  alreadyPromulgated : Bool := false
  deriving Repr

def modeledAmendmentConfirmation (p : AmendmentProcess) : Bool :=
  p.proceduralFactsEstablished &&
  p.proposalCompliesWithArticle128 &&
  decide (20 ≤ p.publicationDays) &&
  decide (p.publicationDays ≤ p.daysFromPublicationToAssembly) &&
  decide (p.daysFromPublicationToAssembly ≤ 60) &&
  amendmentAssemblyVote p.assembly &&
  decide (p.daysFromAssemblyToReferendum ≤ 30) &&
  amendmentReferendum p.referendum

/-- 절차 자료가 확정되지 않은 경우 내부 Bool의 부정값을 법률판단으로 사용하지 않는다. -/
def assessModeledAmendmentConfirmation (p : AmendmentProcess) : Finding :=
  assess p.proceduralFactsEstablished (modeledAmendmentConfirmation p)

def immediatePromulgationDutyOutstanding (p : AmendmentProcess) : Bool :=
  modeledAmendmentConfirmation p && !p.alreadyPromulgated

theorem unestablished_procedural_facts_are_unresolved (p : AmendmentProcess)
    (h : p.proceduralFactsEstablished = false) :
    assessModeledAmendmentConfirmation p = .unresolved := by
  simp [assessModeledAmendmentConfirmation, assess, h]

theorem established_confirmation_has_positive_assessment (p : AmendmentProcess)
    (hf : p.proceduralFactsEstablished = true)
    (hc : modeledAmendmentConfirmation p = true) :
    assessModeledAmendmentConfirmation p = .established := by
  simp [assessModeledAmendmentConfirmation, assess, hf, hc]

theorem special_rule_blocks_the_general_route (v : AssemblyVote) :
    ordinaryResolution v false = false := by rfl

theorem general_route_iff (v : AssemblyVote) :
    ordinaryResolution v true = true ↔
    0 < v.totalMembers ∧ v.yesVotes ≤ v.presentMembers ∧
    v.presentMembers ≤ v.totalMembers ∧
    v.totalMembers < 2 * v.presentMembers ∧
    v.presentMembers < 2 * v.yesVotes := by
  simp [ordinaryResolution, article49Arithmetic, assemblyCountsWellFormed,
    strictMajority, Bool.and_eq_true, and_assoc]

theorem amendment_assembly_iff (v : AssemblyVote) :
    amendmentAssemblyVote v = true ↔
    0 < v.totalMembers ∧ v.yesVotes ≤ v.presentMembers ∧
    v.presentMembers ≤ v.totalMembers ∧
    2 * v.totalMembers ≤ 3 * v.yesVotes := by
  simp [amendmentAssemblyVote, assemblyCountsWellFormed,
    atLeastTwoThirds, Bool.and_eq_true, and_assoc]

theorem amendment_quorum_implies_general_arithmetic (v : AssemblyVote)
    (h : amendmentAssemblyVote v = true) :
    article49Arithmetic v = true := by
  have hv := (amendment_assembly_iff v).mp h
  simp only [article49Arithmetic, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [assemblyCountsWellFormed, hv.1, hv.2.1, hv.2.2.1]
  · apply (strictMajority_iff _ _).2
    omega
  · apply (strictMajority_iff _ _).2
    omega

theorem half_attendance_fails (total present yes : Nat)
    (h : 2 * present = total) :
    article49Arithmetic ⟨total, present, yes⟩ = false := by
  simp [article49Arithmetic, strictMajority, h]

theorem half_yes_votes_fail (total present yes : Nat)
    (h : 2 * yes = present) :
    article49Arithmetic ⟨total, present, yes⟩ = false := by
  simp [article49Arithmetic, strictMajority, h]

theorem invalid_assembly_counts_fail (v : AssemblyVote)
    (h : v.presentMembers < v.yesVotes) :
    amendmentAssemblyVote v = false := by
  have hn : ¬ v.yesVotes ≤ v.presentMembers := by omega
  simp [amendmentAssemblyVote, assemblyCountsWellFormed, hn]

theorem referendum_iff (r : ReferendumVote) :
    amendmentReferendum r = true ↔
    0 < r.eligibleVoters ∧ r.yesVotes ≤ r.actualVoters ∧
    r.actualVoters ≤ r.eligibleVoters ∧
    r.eligibleVoters < 2 * r.actualVoters ∧
    r.actualVoters < 2 * r.yesVotes := by
  simp [amendmentReferendum, referendumCountsWellFormed, strictMajority,
    Bool.and_eq_true, and_assoc]

theorem exactly_half_turnout_fails (eligible actual yes : Nat)
    (h : 2 * actual = eligible) :
    amendmentReferendum ⟨eligible, actual, yes⟩ = false := by
  simp [amendmentReferendum, strictMajority, h]

theorem exactly_half_referendum_yes_fails (eligible actual yes : Nat)
    (h : 2 * yes = actual) :
    amendmentReferendum ⟨eligible, actual, yes⟩ = false := by
  simp [amendmentReferendum, strictMajority, h]

theorem confirmation_requires_assembly (p : AmendmentProcess)
    (h : modeledAmendmentConfirmation p = true) :
    amendmentAssemblyVote p.assembly = true := by
  simp only [modeledAmendmentConfirmation, Bool.and_eq_true] at h
  exact h.1.1.2

theorem confirmation_requires_referendum (p : AmendmentProcess)
    (h : modeledAmendmentConfirmation p = true) :
    amendmentReferendum p.referendum = true := by
  simp only [modeledAmendmentConfirmation, Bool.and_eq_true] at h
  exact h.2

theorem confirmation_requires_minimum_publication (p : AmendmentProcess)
    (h : modeledAmendmentConfirmation p = true) : 20 ≤ p.publicationDays := by
  simp only [modeledAmendmentConfirmation, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1.1.1.2

theorem no_referendum_cannot_be_confirmation (p : AmendmentProcess)
    (h : amendmentReferendum p.referendum = false) :
    modeledAmendmentConfirmation p = false := by
  simp [modeledAmendmentConfirmation, h]

theorem late_assembly_cannot_be_confirmation (p : AmendmentProcess)
    (h : 60 < p.daysFromPublicationToAssembly) :
    modeledAmendmentConfirmation p = false := by
  have hn : ¬ p.daysFromPublicationToAssembly ≤ 60 := by omega
  simp [modeledAmendmentConfirmation, hn]

theorem late_referendum_cannot_be_confirmation (p : AmendmentProcess)
    (h : 30 < p.daysFromAssemblyToReferendum) :
    modeledAmendmentConfirmation p = false := by
  have hn : ¬ p.daysFromAssemblyToReferendum ≤ 30 := by omega
  simp [modeledAmendmentConfirmation, hn]

theorem promulgation_is_distinct_from_confirmation (p : AmendmentProcess) :
    modeledAmendmentConfirmation { p with alreadyPromulgated := true } =
    modeledAmendmentConfirmation { p with alreadyPromulgated := false } := by
  rfl

def ordinaryBoundaryWitness : AssemblyVote := ⟨300, 151, 76⟩
def amendmentBoundaryWitness : AssemblyVote := ⟨300, 200, 200⟩
def insufficientAmendmentWitness : AssemblyVote := ⟨300, 200, 199⟩
def referendumBoundaryWitness : ReferendumVote := ⟨1000, 501, 251⟩

theorem ordinary_majority_is_not_amendment_majority :
    ordinaryResolution ordinaryBoundaryWitness true = true ∧
    amendmentAssemblyVote ordinaryBoundaryWitness = false := by decide

theorem two_thirds_boundary_300 :
    amendmentAssemblyVote amendmentBoundaryWitness = true ∧
    amendmentAssemblyVote insufficientAmendmentWitness = false := by decide

theorem referendum_strict_boundaries_1000 :
    amendmentReferendum referendumBoundaryWitness = true ∧
    amendmentReferendum ⟨1000, 500, 500⟩ = false ∧
    amendmentReferendum ⟨1000, 600, 300⟩ = false := by decide

def confirmedProcessWitness : AmendmentProcess :=
  { assembly := amendmentBoundaryWitness
    referendum := referendumBoundaryWitness
    proposalCompliesWithArticle128 := true
    publicationDays := 20
    daysFromPublicationToAssembly := 60
    daysFromAssemblyToReferendum := 30
    proceduralFactsEstablished := true }

def failedReferendumWitness : AmendmentProcess :=
  { confirmedProcessWitness with referendum := ⟨1000, 600, 300⟩ }

theorem assembly_alone_does_not_confirm_amendment :
    amendmentAssemblyVote failedReferendumWitness.assembly = true ∧
    modeledAmendmentConfirmation failedReferendumWitness = false := by decide

theorem process_boundary_example :
    modeledAmendmentConfirmation confirmedProcessWitness = true ∧
    modeledAmendmentConfirmation
      { confirmedProcessWitness with publicationDays := 19 } = false ∧
    modeledAmendmentConfirmation
      { confirmedProcessWitness with daysFromPublicationToAssembly := 61 } = false ∧
    modeledAmendmentConfirmation
      { confirmedProcessWitness with daysFromAssemblyToReferendum := 31 } = false := by
  decide

theorem confirmation_can_precede_promulgation :
    modeledAmendmentConfirmation confirmedProcessWitness = true ∧
    immediatePromulgationDutyOutstanding confirmedProcessWitness = true := by decide

theorem not_every_ordinary_vote_passes_amendment :
    ¬ (∀ v : AssemblyVote, ordinaryResolution v true = true →
      amendmentAssemblyVote v = true) := by
  intro h
  have hc := h ordinaryBoundaryWitness ordinary_majority_is_not_amendment_majority.1
  simp [ordinary_majority_is_not_amendment_majority.2] at hc

end KrLaw.Rules.Constitution

end

-- 원본 KrLaw/Rules/RelativeReferences.lean
-- SHA-256 98b95131028b49a92ca26e9fc998a5dff82ae195b72544be6f01bdd337d82bf5
section

/-!
# 조문 삽입이 상대인용의 기계적 해석에 미치는 영향

사례: 민법 제53조의 "전3조"와 제52조의2의 삽입.
현재 조문 출처: https://www.law.go.kr/법령/민법/제53조
현재 조문 출처: https://www.law.go.kr/법령/민법/제52조의2
제52조의2 신설: 법률 제6544호, 공포 2001. 12. 29., 시행 2002. 7. 1.
공식 개정문: https://www.law.go.kr/LSW/lsRvsDocListP.do?chrClsCd=010202&lsId=001706&lsRvsGubun=all
이 법의 개정명령에 제53조는 포함되지 않는다. 역사 원문은 자료 계층에 별도 보존한다.

증명할 가정은 "정렬된 목록에서 뒤로 N개를 센다"는 순번 해석이다.
이것이 한국법상 "전3조"의 올바른 지칭대상이라는 법률명제를 가정하거나 증명하지
않는다. 입법 취지, 연혁에 따른 해석, 가지번호 조문을 세는 방식도 별도 검토한다.
아래 목록은 제53조 앞의 비교에 필요한 고정 부분목록이며 민법 전체가 아니다.

이 사례가 최초 발견이라는 주장은 하지 않는다. 선행 연구의 해당 문제 지적과
공식 현행·역사 자료는 프로젝트 보고서에서 별도로 인용한다.
-/

namespace KrLaw.Rules.RelativeReferences

/-- 본조는 branch=0, 제52조의2는 main=52·branch=2로 구별한다. -/
structure ArticleId where
  main : Nat
  branch : Nat := 0
  deriving DecidableEq, Repr

def article50 : ArticleId := ⟨50, 0⟩
def article51 : ArticleId := ⟨51, 0⟩
def article52 : ArticleId := ⟨52, 0⟩
def article52_2 : ArticleId := ⟨52, 2⟩

def preInsertionWindow : List ArticleId :=
  [article50, article51, article52]

def postInsertionWindow : List ArticleId :=
  [article50, article51, article52, article52_2]

/-- 비교 대상 조문 앞의 정렬된 목록에서 마지막 n개를 취하는 해석 가정. -/
def previousN (n : Nat) (orderedPreceding : List ArticleId) : List ArticleId :=
  orderedPreceding.drop (orderedPreceding.length - n)

def explicitTargets : List ArticleId := [article50, article51, article52]

/-- 고정된 식별자 목록 중 주어진 색인에 실제로 있는 항목만 보존한다. -/
def resolveExplicit (targets inventory : List ArticleId) : List ArticleId :=
  targets.filter (fun target => inventory.contains target)

theorem before_insertion_previous_three :
    previousN 3 preInsertionWindow = [article50, article51, article52] := by
  decide

theorem after_insertion_previous_three :
    previousN 3 postInsertionWindow = [article51, article52, article52_2] := by
  decide

theorem insertion_displaces_article50_under_ordinal_reading :
    article50 ∈ previousN 3 preInsertionWindow ∧
    article50 ∉ previousN 3 postInsertionWindow := by
  decide

theorem inserted_branch_enters_ordinal_targets :
    article52_2 ∉ previousN 3 preInsertionWindow ∧
    article52_2 ∈ previousN 3 postInsertionWindow := by
  decide

theorem ordinal_targets_are_not_insertion_stable :
    previousN 3 preInsertionWindow ≠ previousN 3 postInsertionWindow := by
  decide

theorem explicit_targets_remain_available :
    resolveExplicit explicitTargets preInsertionWindow = explicitTargets ∧
    resolveExplicit explicitTargets postInsertionWindow = explicitTargets := by
  decide

theorem equal_target_counts_do_not_show_equal_targets :
    (previousN 3 preInsertionWindow).length = 3 ∧
    (previousN 3 postInsertionWindow).length = 3 ∧
    previousN 3 preInsertionWindow ≠ previousN 3 postInsertionWindow := by
  decide

/-- 법률 연혁과 독립적인 일반 리스트 성질: 뒤의 세 항목이 앞 항목을 밀어낸다. -/
theorem previous_three_of_four (a b c inserted : ArticleId) :
    previousN 3 [a, b, c, inserted] = [b, c, inserted] := by
  rfl

end KrLaw.Rules.RelativeReferences

end

-- 원본 KrLaw.lean
-- SHA-256 a739eac51a1287caad8d82d030de00612322850f78703c9c649ad59fb5f91c77
section


end

-- 원본 KrLaw/Audit.lean
-- SHA-256 fec84b0d226f4c14574152c912160dba61859aac46c78814b96e619f352054cc
section

/-! tools/verify.py 자동생성: 프로젝트의 모든 명명된 정리의 공리 감사. -/

-- 아래 결과는 선택한 정의에 관한 증명이며 법률 해석의 진실성을 보장하지 않는다.
#print axioms KrLaw.Generated.arbitration_refs_000_checked
#print axioms KrLaw.Generated.arbitration_refs_000_sound
#print axioms KrLaw.Generated.arbitration_refs_001_checked
#print axioms KrLaw.Generated.arbitration_refs_001_sound
#print axioms KrLaw.Generated.arbitration_refs_002_checked
#print axioms KrLaw.Generated.arbitration_refs_002_sound
#print axioms KrLaw.Generated.arbitration_refs_003_checked
#print axioms KrLaw.Generated.arbitration_refs_003_sound
#print axioms KrLaw.Generated.civil_refs_000_checked
#print axioms KrLaw.Generated.civil_refs_000_sound
#print axioms KrLaw.Generated.civil_refs_001_checked
#print axioms KrLaw.Generated.civil_refs_001_sound
#print axioms KrLaw.Generated.civil_refs_002_checked
#print axioms KrLaw.Generated.civil_refs_002_sound
#print axioms KrLaw.Generated.civil_refs_003_checked
#print axioms KrLaw.Generated.civil_refs_003_sound
#print axioms KrLaw.Generated.civil_refs_004_checked
#print axioms KrLaw.Generated.civil_refs_004_sound
#print axioms KrLaw.Generated.civil_refs_005_checked
#print axioms KrLaw.Generated.civil_refs_005_sound
#print axioms KrLaw.Generated.civil_refs_006_checked
#print axioms KrLaw.Generated.civil_refs_006_sound
#print axioms KrLaw.Generated.civil_refs_007_checked
#print axioms KrLaw.Generated.civil_refs_007_sound
#print axioms KrLaw.Generated.civil_refs_008_checked
#print axioms KrLaw.Generated.civil_refs_008_sound
#print axioms KrLaw.Generated.civil_refs_009_checked
#print axioms KrLaw.Generated.civil_refs_009_sound
#print axioms KrLaw.Generated.civil_refs_010_checked
#print axioms KrLaw.Generated.civil_refs_010_sound
#print axioms KrLaw.Generated.civil_refs_011_checked
#print axioms KrLaw.Generated.civil_refs_011_sound
#print axioms KrLaw.Generated.civil_refs_012_checked
#print axioms KrLaw.Generated.civil_refs_012_sound
#print axioms KrLaw.Generated.civil_refs_013_checked
#print axioms KrLaw.Generated.civil_refs_013_sound
#print axioms KrLaw.Generated.civil_refs_014_checked
#print axioms KrLaw.Generated.civil_refs_014_sound
#print axioms KrLaw.Generated.civil_refs_015_checked
#print axioms KrLaw.Generated.civil_refs_015_sound
#print axioms KrLaw.Generated.civil_refs_016_checked
#print axioms KrLaw.Generated.civil_refs_016_sound
#print axioms KrLaw.Generated.civil_refs_017_checked
#print axioms KrLaw.Generated.civil_refs_017_sound
#print axioms KrLaw.Generated.civil_refs_018_checked
#print axioms KrLaw.Generated.civil_refs_018_sound
#print axioms KrLaw.Generated.civil_refs_019_checked
#print axioms KrLaw.Generated.civil_refs_019_sound
#print axioms KrLaw.Generated.civil_refs_020_checked
#print axioms KrLaw.Generated.civil_refs_020_sound
#print axioms KrLaw.Generated.civil_refs_021_checked
#print axioms KrLaw.Generated.civil_refs_021_sound
#print axioms KrLaw.Generated.civil_refs_022_checked
#print axioms KrLaw.Generated.civil_refs_022_sound
#print axioms KrLaw.Generated.civil_refs_023_checked
#print axioms KrLaw.Generated.civil_refs_023_sound
#print axioms KrLaw.Generated.civil_refs_024_checked
#print axioms KrLaw.Generated.civil_refs_024_sound
#print axioms KrLaw.Generated.civil_refs_025_checked
#print axioms KrLaw.Generated.civil_refs_025_sound
#print axioms KrLaw.Generated.civil_refs_026_checked
#print axioms KrLaw.Generated.civil_refs_026_sound
#print axioms KrLaw.Generated.civil_refs_027_checked
#print axioms KrLaw.Generated.civil_refs_027_sound
#print axioms KrLaw.Generated.civil_refs_028_checked
#print axioms KrLaw.Generated.civil_refs_028_sound
#print axioms KrLaw.Generated.civil_refs_029_checked
#print axioms KrLaw.Generated.civil_refs_029_sound
#print axioms KrLaw.Generated.constitution_refs_000_checked
#print axioms KrLaw.Generated.constitution_refs_000_sound
#print axioms KrLaw.Kernel.Model.incomplete_is_unresolved
#print axioms KrLaw.Kernel.Model.complete_true_is_established
#print axioms KrLaw.Kernel.Model.complete_false_is_refuted
#print axioms KrLaw.Kernel.Model.unresolved_is_not_refuted
#print axioms KrLaw.Kernel.Model.strictMajority_iff
#print axioms KrLaw.Kernel.Model.atLeastTwoThirds_iff
#print axioms KrLaw.Kernel.Model.exactly_half_is_not_majority
#print axioms KrLaw.Kernel.Model.exactly_two_thirds_is_included
#print axioms KrLaw.Structure.Sec.live_has
#print axioms KrLaw.Structure.nth_mem
#print axioms KrLaw.Structure.Loc.valid_has
#print axioms KrLaw.Structure.Loc.available_live
#print axioms KrLaw.Structure.Ref.ok_sound
#print axioms KrLaw.Structure.Ref.all_sound
#print axioms KrLaw.Rules.Arbitration.recorded_content_is_sufficient_for_article83
#print axioms KrLaw.Rules.Arbitration.exchanged_accessible_electronics_are_sufficient
#print axioms KrLaw.Rules.Arbitration.inaccessible_content_has_no_electronic_route
#print axioms KrLaw.Rules.Arbitration.unexchanged_electronics_have_no_electronic_route
#print axioms KrLaw.Rules.Arbitration.exchanged_uncontested_pleadings_are_sufficient
#print axioms KrLaw.Rules.Arbitration.silence_without_exchanged_pleadings_is_insufficient
#print axioms KrLaw.Rules.Arbitration.silence_without_an_assertion_is_insufficient
#print axioms KrLaw.Rules.Arbitration.contested_assertion_has_no_pleadings_route
#print axioms KrLaw.Rules.Arbitration.incorporated_reference_deems_existence
#print axioms KrLaw.Rules.Arbitration.reference_without_incorporation_is_insufficient
#print axioms KrLaw.Rules.Arbitration.reference_route_is_preserved_in_summary
#print axioms KrLaw.Rules.Arbitration.writing_route_is_preserved_in_summary
#print axioms KrLaw.Rules.Arbitration.signatures_do_not_change_the_modeled_routes
#print axioms KrLaw.Rules.Arbitration.incomplete_inputs_are_unresolved
#print axioms KrLaw.Rules.Arbitration.out_of_scope_is_unresolved
#print axioms KrLaw.Rules.Arbitration.unsigned_recorded_counterexample
#print axioms KrLaw.Rules.Arbitration.unsigned_electronic_counterexample
#print axioms KrLaw.Rules.Arbitration.electronic_accessibility_boundary
#print axioms KrLaw.Rules.Arbitration.pleadings_versus_ordinary_silence
#print axioms KrLaw.Rules.Arbitration.incorporated_versus_bare_reference
#print axioms KrLaw.Rules.Arbitration.form_does_not_establish_other_validity_requirements
#print axioms KrLaw.Rules.Arbitration.a_signature_is_not_sufficient_for_a_modeled_route
#print axioms KrLaw.Rules.Arbitration.not_every_recognized_route_requires_a_signature
#print axioms KrLaw.Rules.Capacity.adult_has_no_modeled_minority_ground
#print axioms KrLaw.Rules.Capacity.consent_removes_modeled_ground
#print axioms KrLaw.Rules.Capacity.rights_only_removes_modeled_ground
#print axioms KrLaw.Rules.Capacity.release_only_removes_modeled_ground
#print axioms KrLaw.Rules.Capacity.permitted_disposal_removes_modeled_ground
#print axioms KrLaw.Rules.Capacity.permitted_business_removes_modeled_ground
#print axioms KrLaw.Rules.Capacity.business_permission_is_scoped
#print axioms KrLaw.Rules.Capacity.marriage_deeming_removes_modeled_ground
#print axioms KrLaw.Rules.Capacity.statutory_deceit_bar_removes_modeled_ground
#print axioms KrLaw.Rules.Capacity.missing_facts_are_not_a_negative_judgment
#print axioms KrLaw.Rules.Capacity.out_of_scope_is_unresolved
#print axioms KrLaw.Rules.Capacity.modeled_ground_requires_under19
#print axioms KrLaw.Rules.Capacity.eighteen_ordinary_is_candidate
#print axioms KrLaw.Rules.Capacity.nineteenth_birthday_boundary
#print axioms KrLaw.Rules.Capacity.consent_counterexample
#print axioms KrLaw.Rules.Capacity.rights_counterexample
#print axioms KrLaw.Rules.Capacity.release_counterexample
#print axioms KrLaw.Rules.Capacity.disposal_counterexample
#print axioms KrLaw.Rules.Capacity.business_counterexample
#print axioms KrLaw.Rules.Capacity.business_scope_boundary
#print axioms KrLaw.Rules.Capacity.marriage_counterexample
#print axioms KrLaw.Rules.Capacity.deceit_counterexample
#print axioms KrLaw.Rules.Capacity.not_all_under19_acts_have_modeled_ground
#print axioms KrLaw.Rules.Constitution.unestablished_procedural_facts_are_unresolved
#print axioms KrLaw.Rules.Constitution.established_confirmation_has_positive_assessment
#print axioms KrLaw.Rules.Constitution.special_rule_blocks_the_general_route
#print axioms KrLaw.Rules.Constitution.general_route_iff
#print axioms KrLaw.Rules.Constitution.amendment_assembly_iff
#print axioms KrLaw.Rules.Constitution.amendment_quorum_implies_general_arithmetic
#print axioms KrLaw.Rules.Constitution.half_attendance_fails
#print axioms KrLaw.Rules.Constitution.half_yes_votes_fail
#print axioms KrLaw.Rules.Constitution.invalid_assembly_counts_fail
#print axioms KrLaw.Rules.Constitution.referendum_iff
#print axioms KrLaw.Rules.Constitution.exactly_half_turnout_fails
#print axioms KrLaw.Rules.Constitution.exactly_half_referendum_yes_fails
#print axioms KrLaw.Rules.Constitution.confirmation_requires_assembly
#print axioms KrLaw.Rules.Constitution.confirmation_requires_referendum
#print axioms KrLaw.Rules.Constitution.confirmation_requires_minimum_publication
#print axioms KrLaw.Rules.Constitution.no_referendum_cannot_be_confirmation
#print axioms KrLaw.Rules.Constitution.late_assembly_cannot_be_confirmation
#print axioms KrLaw.Rules.Constitution.late_referendum_cannot_be_confirmation
#print axioms KrLaw.Rules.Constitution.promulgation_is_distinct_from_confirmation
#print axioms KrLaw.Rules.Constitution.ordinary_majority_is_not_amendment_majority
#print axioms KrLaw.Rules.Constitution.two_thirds_boundary_300
#print axioms KrLaw.Rules.Constitution.referendum_strict_boundaries_1000
#print axioms KrLaw.Rules.Constitution.assembly_alone_does_not_confirm_amendment
#print axioms KrLaw.Rules.Constitution.process_boundary_example
#print axioms KrLaw.Rules.Constitution.confirmation_can_precede_promulgation
#print axioms KrLaw.Rules.Constitution.not_every_ordinary_vote_passes_amendment
#print axioms KrLaw.Rules.RelativeReferences.before_insertion_previous_three
#print axioms KrLaw.Rules.RelativeReferences.after_insertion_previous_three
#print axioms KrLaw.Rules.RelativeReferences.insertion_displaces_article50_under_ordinal_reading
#print axioms KrLaw.Rules.RelativeReferences.inserted_branch_enters_ordinal_targets
#print axioms KrLaw.Rules.RelativeReferences.ordinal_targets_are_not_insertion_stable
#print axioms KrLaw.Rules.RelativeReferences.explicit_targets_remain_available
#print axioms KrLaw.Rules.RelativeReferences.equal_target_counts_do_not_show_equal_targets
#print axioms KrLaw.Rules.RelativeReferences.previous_three_of_four

end

-- 원본 third_party/lean-us-law-LICENSE
-- SHA-256 a2010f343487d3f7618affe54f789f5487602331c0a8d03f49e9a7c547cf0499
/-
Creative Commons Legal Code

CC0 1.0 Universal

    CREATIVE COMMONS CORPORATION IS NOT A LAW FIRM AND DOES NOT PROVIDE
    LEGAL SERVICES. DISTRIBUTION OF THIS DOCUMENT DOES NOT CREATE AN
    ATTORNEY-CLIENT RELATIONSHIP. CREATIVE COMMONS PROVIDES THIS
    INFORMATION ON AN "AS-IS" BASIS. CREATIVE COMMONS MAKES NO WARRANTIES
    REGARDING THE USE OF THIS DOCUMENT OR THE INFORMATION OR WORKS
    PROVIDED HEREUNDER, AND DISCLAIMS LIABILITY FOR DAMAGES RESULTING FROM
    THE USE OF THIS DOCUMENT OR THE INFORMATION OR WORKS PROVIDED
    HEREUNDER.

Statement of Purpose

The laws of most jurisdictions throughout the world automatically confer
exclusive Copyright and Related Rights (defined below) upon the creator
and subsequent owner(s) (each and all, an "owner") of an original work of
authorship and/or a database (each, a "Work").

Certain owners wish to permanently relinquish those rights to a Work for
the purpose of contributing to a commons of creative, cultural and
scientific works ("Commons") that the public can reliably and without fear
of later claims of infringement build upon, modify, incorporate in other
works, reuse and redistribute as freely as possible in any form whatsoever
and for any purposes, including without limitation commercial purposes.
These owners may contribute to the Commons to promote the ideal of a free
culture and the further production of creative, cultural and scientific
works, or to gain reputation or greater distribution for their Work in
part through the use and efforts of others.

For these and/or other purposes and motivations, and without any
expectation of additional consideration or compensation, the person
associating CC0 with a Work (the "Affirmer"), to the extent that he or she
is an owner of Copyright and Related Rights in the Work, voluntarily
elects to apply CC0 to the Work and publicly distribute the Work under its
terms, with knowledge of his or her Copyright and Related Rights in the
Work and the meaning and intended legal effect of CC0 on those rights.

1. Copyright and Related Rights. A Work made available under CC0 may be
protected by copyright and related or neighboring rights ("Copyright and
Related Rights"). Copyright and Related Rights include, but are not
limited to, the following:

  i. the right to reproduce, adapt, distribute, perform, display,
     communicate, and translate a Work;
 ii. moral rights retained by the original author(s) and/or performer(s);
iii. publicity and privacy rights pertaining to a person's image or
     likeness depicted in a Work;
 iv. rights protecting against unfair competition in regards to a Work,
     subject to the limitations in paragraph 4(a), below;
  v. rights protecting the extraction, dissemination, use and reuse of data
     in a Work;
 vi. database rights (such as those arising under Directive 96/9/EC of the
     European Parliament and of the Council of 11 March 1996 on the legal
     protection of databases, and under any national implementation
     thereof, including any amended or successor version of such
     directive); and
vii. other similar, equivalent or corresponding rights throughout the
     world based on applicable law or treaty, and any national
     implementations thereof.

2. Waiver. To the greatest extent permitted by, but not in contravention
of, applicable law, Affirmer hereby overtly, fully, permanently,
irrevocably and unconditionally waives, abandons, and surrenders all of
Affirmer's Copyright and Related Rights and associated claims and causes
of action, whether now known or unknown (including existing as well as
future claims and causes of action), in the Work (i) in all territories
worldwide, (ii) for the maximum duration provided by applicable law or
treaty (including future time extensions), (iii) in any current or future
medium and for any number of copies, and (iv) for any purpose whatsoever,
including without limitation commercial, advertising or promotional
purposes (the "Waiver"). Affirmer makes the Waiver for the benefit of each
member of the public at large and to the detriment of Affirmer's heirs and
successors, fully intending that such Waiver shall not be subject to
revocation, rescission, cancellation, termination, or any other legal or
equitable action to disrupt the quiet enjoyment of the Work by the public
as contemplated by Affirmer's express Statement of Purpose.

3. Public License Fallback. Should any part of the Waiver for any reason
be judged legally invalid or ineffective under applicable law, then the
Waiver shall be preserved to the maximum extent permitted taking into
account Affirmer's express Statement of Purpose. In addition, to the
extent the Waiver is so judged Affirmer hereby grants to each affected
person a royalty-free, non transferable, non sublicensable, non exclusive,
irrevocable and unconditional license to exercise Affirmer's Copyright and
Related Rights in the Work (i) in all territories worldwide, (ii) for the
maximum duration provided by applicable law or treaty (including future
time extensions), (iii) in any current or future medium and for any number
of copies, and (iv) for any purpose whatsoever, including without
limitation commercial, advertising or promotional purposes (the
"License"). The License shall be deemed effective as of the date CC0 was
applied by Affirmer to the Work. Should any part of the License for any
reason be judged legally invalid or ineffective under applicable law, such
partial invalidity or ineffectiveness shall not invalidate the remainder
of the License, and in such case Affirmer hereby affirms that he or she
will not (i) exercise any of his or her remaining Copyright and Related
Rights in the Work or (ii) assert any associated claims and causes of
action with respect to the Work, in either case contrary to Affirmer's
express Statement of Purpose.

4. Limitations and Disclaimers.

 a. No trademark or patent rights held by Affirmer are waived, abandoned,
    surrendered, licensed or otherwise affected by this document.
 b. Affirmer offers the Work as-is and makes no representations or
    warranties of any kind concerning the Work, express, implied,
    statutory or otherwise, including without limitation warranties of
    title, merchantability, fitness for a particular purpose, non
    infringement, or the absence of latent or other defects, accuracy, or
    the present or absence of errors, whether or not discoverable, all to
    the greatest extent permissible under applicable law.
 c. Affirmer disclaims responsibility for clearing rights of other persons
    that may apply to the Work or any use thereof, including without
    limitation any person's Copyright and Related Rights in the Work.
    Further, Affirmer disclaims responsibility for obtaining any necessary
    consents, permissions or other rights required for any use of the
    Work.
 d. Affirmer understands and acknowledges that Creative Commons is not a
    party to this document and has no duty or obligation with respect to
    this CC0 or use of the Work.

-/
