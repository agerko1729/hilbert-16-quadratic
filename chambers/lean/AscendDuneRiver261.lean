import AscendDuneSlide261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}


open FourCycles
open FourCycles.Perko (Chart)
open scoped ContDiff
variable {u : Site} {z : Plane} {t y : ℝ}
namespace River
variable (c : Chart)
def center (y : ℝ) : Plane := (-c.g/y,y)
theorem formula (y : ℝ) : c.R y = c.q*(-c.g/y)^2+c.B*(-c.g/y)*y+c.C*y^2+c.d*(-c.g/y)+c.e*y+c.j := by
  simp [FourCycles.Perko.Chart.R,Chart.field,Poly.eval]
theorem null (hy : y≠0) : c.field.eval (center c y)=(c.R y,0) := by
  ext
  · rfl
  simp [Chart.field,Field.eval,Poly.eval,center,hy]
theorem eq_center (hy : z.2≠0) (hz : c.field.eval z=0) :
    z=center c z.2 ∧ c.R z.2=0 := by
  have ht := congrArg Prod.snd hz
  simp [Chart.field,Field.eval,Poly.eval] at ht
  have he : z=center c z.2 := Prod.ext ((eq_div_iff hy).mpr (by linarith only [ht])) rfl
  rw [he,null c hy] at hz
  exact ⟨he,congrArg Prod.fst hz⟩
theorem reg (hy : y≠0) : AnalyticAt ℝ c.R y := by
  apply ContDiffAt.analyticAt
  unfold FourCycles.Perko.Chart.R Poly.eval
  fun_prop
theorem slope (hy : y≠0) : HasDerivAt c.R (-c.field.det (center c y)/y) y := by
  have hu := hasDerivAt_id' y
  have hv := (hasDerivAt_const y (-c.g)).div hu hy
  have he := (((((hv.pow 2).const_mul c.q).add ((hv.const_mul c.B).mul hu)).add
    ((hu.pow 2).const_mul c.C)).add (hv.const_mul c.d)).add (hu.const_mul c.e) |>.add_const c.j
  convert he using 1 <;> first | rfl | (
    simp only [Field.det,Poly.dx,Poly.dy,center,Chart.field,Pi.div_apply,Nat.reduceSub,Nat.cast_ofNat]
    field_simp;ring)
end River
open One.Stable Confinement
variable {c : Chart}
def River (c : Chart) := ∀ z,c.field.eval z=0 → 0<c.field.det z

theorem River.upper (h : River c) (hy : 0<y) (ht : y<t) (hv : c.R y≤0) : c.R t<0 := by
  by_contra! hn
  obtain ⟨r,hr,he,hd⟩ := find_cross true ht (fun r hr=>River.reg c (hy.trans_le hr.1).ne') ⟨hv,hn⟩
  have hp := hy.trans_le hr.1
  have hz := h (River.center c r) (by rw [River.null c hp.ne',he];rfl)
  change 0≤deriv c.R r at hd
  rw [(River.slope c hp.ne').deriv] at hd
  exact (div_neg_of_neg_of_pos (neg_neg_of_pos hz) hp).not_ge hd

theorem River.above (h : River c) (hy : 0<y) (ht : y<t) (hv : 0≤c.R t) : 0<c.R y :=
  lt_of_not_ge fun hn=>(h.upper hy ht hn).not_ge hv
theorem River.single (h : River c) (hz : c.field.eval z=0) (hm : c.field.eval m=0)
    (hy : 0<z.2) (ht : 0<m.2) : z=m := by
  obtain ⟨ha,hb⟩ := River.eq_center c hy.ne' hz
  obtain ⟨hc,hd⟩ := River.eq_center c ht.ne' hm
  rcases lt_trichotomy z.2 m.2 with he|he|he
  · exact ((h.upper hy he hb.le).ne hd).elim
  · exact (ha.trans (congrArg (River.center c) he)).trans hc.symm
  exact ((h.upper ht he hd.le).ne hb).elim
end Chambers.Ascend.Dune
