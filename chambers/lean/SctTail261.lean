import SctHeight261

/-! The middle positive root can be followed to smaller
    saddle traces as long as a negative value exists
    to its right. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
variable (P : Base)

def slice (c : ℝ) : RawBase := ((P.a,P.b),(P.h,c))
def lower (c : ℝ) := (P.slice c).lift
def tail (c : ℝ) := ∃ x>P.z, (P.slice c).poly x<0
theorem cont_slice : Continuous P.slice := by unfold slice;fun_prop
theorem ends : P.slice P.d=P.1 := rfl
theorem diff (c e x : ℝ) : (P.slice c).poly x-(P.slice e).poly x=(e-c)*(1+x^2) := by
  unfold RawBase.poly slice RawBase.embed cubic a b h d;ring
theorem cont_tail : IsOpen {c | P.tail c} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro c ⟨x,hx,hg⟩
  have hc : Continuous (fun c => (P.slice c).poly x) := by
    unfold RawBase.poly slice RawBase.embed cubic a b h d;fun_prop
  exact (hc.continuousAt.eventually_lt_const hg).mono fun _ h => ⟨x,hx,h⟩

variable {P} {c e : ℝ}
theorem tail.up (h : P.tail c) (hc : c≤e) : P.tail e := by
  obtain ⟨x,hx,hh⟩ := h
  refine ⟨x,hx,?_⟩
  have h := mul_nonneg (sub_nonneg.mpr hc) (show 0≤1+x^2 by positivity)
  linarith only [P.diff c e x,h,hh]

theorem Valid.tail (v : P.Valid) : P.tail P.d := by
  obtain ⟨x,hx,h⟩ := ((eventually_mem_nhdsWithin (s:=Ioi P.z)).and v.root.both.2).exists
  exact ⟨x,hx,h⟩

theorem Valid.end_lower (v : P.Valid) : P.lower P.d=P := v.lift

theorem tail.valid (hc : P.tail c) (v : P.Valid) (he : c≤P.d) :
    (P.lower c).Valid ∧ P.z≤(P.lower c).z := by
  rcases he.eq_or_lt with rfl|he
  · rw [v.end_lower];exact ⟨v,le_rfl⟩
  obtain ⟨x,hx,hh⟩ := hc
  have hk := P.diff c P.d P.z
  rw [P.ends,v.root.1,sub_zero] at hk
  obtain ⟨z,⟨hz,_⟩,hr⟩ := RawBase.descend hx (hk.symm ▸ mul_pos (sub_pos.mpr he) (by positivity)) hh
  exact ⟨hr.valid (v.pos.trans hz) v.gap,hz.le.trans_eq hr.picked.symm⟩

theorem tail.descend (hc : P.tail c) (v : P.Valid) {s : ℝ} (hs : s∈Icc c P.d) :
    (P.lower s).Valid := ((hc.up hs.1).valid v hs.2).1

theorem tail.cont (hc : P.tail c) (v : P.Valid) : ContinuousOn P.lower (Icc c P.d) := by
  intro x hx
  have hu : ContinuousAt RawBase.lift (P.slice x) := (hc.descend v hx).root.contLift
  exact (hu.comp P.cont_slice.continuousAt).continuousWithinAt

theorem Valid.negative (v : P.Valid) (hd : P.d≤0) : P.first<0 := by
  have hr := v.zero
  have hm := v.middle
  have hb := v.gap.bpos
  unfold cubic at hr
  unfold w k at hm
  have hz := v.pos
  have hp : 0<P.a+2*P.b-1 := by
    linarith only [hm,mul_nonpos_of_nonpos_of_nonneg hd hz.le,sq_nonneg P.z,hb]
  have hh : P.d<P.h := by
    linarith only [hr,mul_lt_mul_of_pos_right hm hz,pow_pos hz 3,mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg P.z)]
  unfold first SecWeak.ell
  linarith only [mul_lt_mul_of_pos_left hh hp,mul_nonpos_of_nonneg_of_nonpos (show 0≤P.b+1 by linarith only [hb]) hd]

theorem Valid.bound (v : P.Valid) : P.z ≤ P.d^2+P.a := by
  have hm := v.middle
  unfold w k at hm
  linarith only [hm,v.gap.bpos,sq_nonneg (P.z-P.d),sq_nonneg (P.z-1/2),sq_nonneg P.z]

end Chambers.Sct.Base
