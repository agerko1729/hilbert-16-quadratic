import ReefConvex261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
theorem Ready.stable (h:Ready w):∀ᶠ a in 𝓝 w,Ready a:=by
  have hq:Continuous (fun z:Site=>Q z.1):=by fun_prop
  have hu:Continuous u:=by unfold u;fun_prop
  have hh:Continuous size:=by unfold size u;fun_prop
  filter_upwards [hq.continuousAt.eventually_const_lt h.lo,hq.continuousAt.eventually_lt_const h.hi,
    hu.continuousAt.eventually_ne h.nz,hh.continuousAt.eventually_const_lt h.pos] with w ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩
def Away (z:Space):=W z≠0 ∧ 5*V z-T z≠0
theorem Domain.away (h:z∈Domain i):Away z:=by
  have he:=left_ne_zero_of_mul (Domain.basic h).2.2.2.2.ne'
  exact ⟨right_ne_zero_of_mul he,left_ne_zero_of_mul he⟩
theorem Away.stable (h:Away z):∀ᶠ v in 𝓝 z,Away v:=by
  have hc:Continuous (fun z:Space=>5*V z-T z):=by unfold T;fun_prop
  exact (continuousAt_snd.eventually_ne h.1).and (hc.continuousAt.eventually_ne h.2)
theorem Home.nth (h:Home z) (ha:Away z):Hopf.second (G (axis z)) mark≠0:=by
  rw [h.second]
  have hh:=h.branch
  have hp:=h.large
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h.speed.ne' ha.2) ha.1) (by positivity)
theorem Ready.ident (h:Ready w) (ha:Away w.1) (ht:w.2.2=0) (hf:Hopf.first (G w) mark=0):w=axis w.1:=by
  rw [h.offset ht,div_eq_zero_iff] at hf
  have hg:=h.large
  have hp:=h.pos
  have he:=neg_eq_zero.mp (hf.resolve_right (by positivity))
  have hb:=mul_ne_zero (div_ne_zero h.t.ne' h.nz) ha.1
  exact Prod.ext rfl (Prod.ext ((mul_eq_zero.mp he).resolve_left hb) ht)
theorem Ready.nth (h:Ready w) (ha:Away w.1) (ht:w.2.2=0) (hf:Hopf.first (G w) mark=0):
    Hopf.second (G w) mark≠0:=by
  have hu:=h.ident ha ht hf
  have hh:Home w.1:=by unfold Home;rw [←hu];exact h
  rw [hu]
  exact hh.nth ha
theorem Ready.flat (h:Ready w) (ht:w.2.2=0):ZeroTrace (field (G w)) mark:=
  Hopf.zeroTrace ((speed w).trans ht) (by rw [area];exact h.large)
end Chambers.Rock.Reef