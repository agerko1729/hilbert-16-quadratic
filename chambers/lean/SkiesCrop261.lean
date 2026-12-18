import SkiesTrim261

/-! Renormalization after a finite secant perturbation. -/
open Set Function
noncomputable section
namespace Chambers.Skies.Trim
open Chambers.Affine Wheel
variable (r : Trim)
def x (q : ℝ) := r.a*q/(1+q*r.e)
def A := r.w.A*(1-r.w.v*r.e)
def v := r.w.v*(1+r.w.A*r.e)
def k := r.w.k/r.d
def X (s : ℝ) := r.a*(r.d*s-r.u*r.w.A*r.w.v)
def crop (s : ℝ) := Trine.Data.weave r.k r.A (r.x r.b) (r.x r.c) r.v (r.X s)
def M : Matrix2 := ((r.d,0),(-r.u*r.w.A*r.w.v,1/r.a))
def off : Plane := (r.delta,r.e/r.a)
def map (p : Plane) := act r.M p+r.off
def Q (p : Plane) := Trine.Data.driftQ p+(r.t-r.u*p.2)*r.w.bridgeLine p

theorem excess (s : ℝ) : (r.crop s).excess=r.X s := Trine.Data.weave_excess _ _ _ _ _ _
theorem ext_prod : r.A*r.v=r.w.A*r.w.v*r.a := by unfold A v a;ring
theorem midmap (p : Plane) : r.map p=(r.d*p.1-r.u*r.w.A*r.w.v*p.2+r.delta,(p.2+r.e)/r.a) := by
  ext <;> simp [map,M,act,off] <;> ring

namespace Ok
variable {r} (h : r.Ok) {q z : ℝ}
include h
theorem idA : r.x r.w.A=r.A := by unfold x A a;field_simp [h.ea.ne']
theorem kp : 1<r.k := (lt_div_iff₀ h.dp).mpr (by unfold d;linarith only [h.uc,h.root.k])
theorem xp (hq : 0<q) : 0<r.x q := div_pos (mul_pos h.ap hq) (h.plus hq.le)
theorem order (hq : 0≤q) (hz : q<z) : r.x q<r.x z := by
  apply (div_lt_div_iff₀ (h.plus hq) (h.plus (hq.trans hz.le))).mpr
  linarith only [mul_lt_mul_of_pos_left hz h.ap]
theorem bA : r.x r.b<r.A := (h.order h.b.1 (h.b.2.trans_lt h.root.hA)).trans_eq h.idA
theorem vp : 0<r.v := mul_pos h.root.v h.ea
theorem Ap : 0<r.A := mul_pos h.root.posA (sub_pos.mpr h.ev)
theorem root' (hp : 0<r.c) (hb : r.c<r.b) (s : ℝ) : (r.crop s).Roots :=
  ⟨h.kp,h.bA,h.order h.c.1 hb,h.xp hp,h.vp⟩

theorem fact : r.a=r.weight*(1+r.b*r.e)*(1+r.c*r.e) := by
  have he := h.factor (-r.e)
  unfold quad at he;rw [h.te] at he
  unfold d gap j at he
  unfold a;linarith only [he]
theorem xb : r.x r.b=r.weight*r.b*(1+r.c*r.e) := by
  unfold x;rw [h.fact];field_simp [(h.plus h.b.1).ne']
theorem xc : r.x r.c=r.weight*r.c*(1+r.b*r.e) := by
  unfold x;rw [h.fact];apply (div_eq_iff (h.plus h.c.1).ne').mpr;ring
theorem sum : r.x r.b+r.x r.c=r.d*(r.w.B+r.w.C)-r.delta+r.e*(r.w.B*r.w.C-r.u*r.j) := by
  rw [h.xb,h.xc];have ht := h.ts;have hu := h.us
  rw [h.te] at ht;unfold j gap d delta at *
  linear_combination ht+2*r.e*hu
theorem prod : r.x r.b*r.x r.c=r.a*(r.w.B*r.w.C-r.u*r.j) := by
  rw [h.xb,h.xc,h.us,h.fact];ring
theorem phase (s : ℝ) : (r.crop s).phase=r.a*r.d*(s-r.w.B*r.w.C) := by
  have he := r.excess s
  change (r.crop s).phase+r.x r.b*r.x r.c=r.X s at he
  rw [h.prod] at he
  unfold X d j at *;linarith only [he]
theorem direct : 0<determinant r.M := by
  simpa [M,determinant,wedge,div_eq_mul_inv] using div_pos h.dp h.ap

theorem split (p : Plane) (s : ℝ) : (r.crop s).splitLine (r.map p)=r.d*r.w.splitLine p := by
  rw [midmap]
  change r.d*p.1-r.u*r.w.A*r.w.v*p.2+r.delta+r.x r.b+r.x r.c-r.x r.b*r.x r.c*((p.2+r.e)/r.a)=_
  rw [add_assoc _ (r.x r.b),h.sum,h.prod]
  field_simp [h.ap.ne'];unfold d j Trine.Data.splitLine;ring
theorem bridge (p : Plane) (s : ℝ) : (r.crop s).bridgeLine (r.map p)=r.d*r.w.bridgeLine p := by
  rw [midmap]
  change r.d*p.1-r.u*r.w.A*r.w.v*p.2+r.delta+r.A-r.v+r.A*r.v*((p.2+r.e)/r.a)=_
  rw [ext_prod]
  field_simp [h.ap.ne'];unfold A v d delta Trine.Data.bridgeLine;ring
theorem transverse (p : Plane) : r.a*Trine.Data.driftQ (r.map p)=r.Q p := by
  rw [midmap];unfold Q Trine.Data.driftQ;dsimp
  field_simp [h.ap.ne'];rw [h.te];unfold a d delta Trine.Data.bridgeLine;ring

theorem west (s : ℝ) : r.map r.w.p=(r.crop s).p := by
  rw [midmap,Trine.Data.pole,Trine.Data.pole]
  change (r.d*(-r.w.A)-r.u*r.w.A*r.w.v*(1/r.w.A)+r.delta,(1/r.w.A+r.e)/r.a)=(-r.A,1/r.A)
  ext <;> dsimp <;> field_simp [h.root.posA.ne',h.ap.ne',h.Ap.ne'] <;> dsimp [A,a,d,delta] <;> ring
theorem east (s : ℝ) : r.map r.w.r=(r.crop s).r := by
  rw [midmap,Trine.Data.mark,Trine.Data.mark]
  change (r.d*r.w.v-r.u*r.w.A*r.w.v*(-1/r.w.v)+r.delta,(-1/r.w.v+r.e)/r.a)=(r.v,-1/r.v)
  ext <;> dsimp <;> field_simp [h.root.v.ne',h.ap.ne',h.vp.ne'] <;> dsimp [v,a,d,delta] <;> ring

end Ok
end Chambers.Skies.Trim