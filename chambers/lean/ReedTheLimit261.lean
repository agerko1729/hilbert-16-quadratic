import ReedRule261

/-! Explicit exclusion of opposite contact at
    high A or very negative affine tilt. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
def theta (p:Plane):=p.2+p.1*(1+p.1)/((1-p.1)*(1+2*p.1)^2)
def unitT (p:Plane):=(1+2*p.1)⁻¹
def cutoff (p:Plane):=ChamberSplitBound.cutoff p.1 (theta p)
def boundE (p:Plane):= -(2*p.1*(cutoff p)^2*(unitT p)^2)/(2*p.1*unitT p)^3

theorem locate (k:Peak v a) (hx:Unit a v x):∃ G:Set Plane, G⊆upperHalfPlane ∧
    Surrounds G (a v) ∧ ReturnAt (decode v).field G (rayReturn (decode v).field (a v)) x ∧ deriv (rayReturn (decode v).field (a v)) x≤1:=by
  obtain ⟨G,_,hr⟩:=hx.1.ray.orbit k.eval hx.1.fix
  have hn:=hx.2
  rw [dr_eq (k.at_hit hx.1).differentiableAt,delta_eq hx.1.ray k.eval,sub_eq_zero] at hn
  have hs:=k.surrounds G hr.periodic
  exact ⟨G,upper_orbit hr.periodic hs k.eval k.height,hs,hr,hn.le⟩
theorem beta_pos (k:Peak v a):0<(decode v).β:=(mul_pos (add_pos one_pos k.well.mode.1) k.well.bound.1.2.2.2).trans k.excess

theorem sealed (k:Peak v a) (ha:0<(decode v).α) (hh:2≤v.2.1) (hx:Unit a v x) (hn:¬Dry v):
    v.2.1<cutoff v.1 ∧ boundE v.1<v.2.2.1:=by
  unfold Dry at hn
  push Not at hn
  obtain ⟨w,hw,he⟩:=hn
  let y:= -w
  let p:=decode v
  have hy:Wall p y:=⟨neg_pos.mpr hw,by simpa [y] using he⟩
  obtain ⟨G,hG,hs,hr,h₁⟩:=locate k hx
  have hq:0<p.q:=k.q
  have hA:0<p.A:=k.well.mode.1
  have hC:0<p.C:=k.well.mode.2.1
  have ht:0<p.t:=by unfold Params.t;positivity
  have hl:p.A<cutoff v.1:=ChamberSplitBound.physical hq k.well.bound.1.2.1 hA ha (beta_pos k)
    k.well.bound.1.2.2.2 le_rfl hy.1 (short k.well hh hy) hy.2.le hG hr h₁
  have hu:2*p.q*p.t<y:=ChamberCollision.single_collision k.well.mode k.eval (k.tr_neg ha) k.height hs hr h₁ hy.1 hy.2 (hy.at_min k.well)
  have hp:=estimates p k.well.bound
  have h₂:=hy.balance k.well
  have h₃:p.e*y^3≤p.e*(2*p.q*p.t)^3:=mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (by positivity) hu.le _) hp.1.le
  have h₄:c₂ p≤p.q*(cutoff v.1)^2*p.t^2:=by
    unfold c₂;gcongr
  refine ⟨hl,?_⟩
  change -(2*p.q*(cutoff v.1)^2*p.t^2)/(2*p.q*p.t)^3<p.e
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith only [h₂,h₃,h₄,mul_pos hC (pow_pos hy.1 4),mul_pos hp.2.2.1 hy.1]

theorem Roof.height (h:Roof f u) (hv:v∈zone f u):Fade.start u.1.1<v.2.1:=by
  rw [hv.1]
  exact (Fade.star hv.2.well.mode.1 hv.2.well.mode.2.2.1).mp (h.pressure hv).1.2.2.2.2.1
theorem Roof.mode (h:Roof f u):0<u.1.1 ∧ u.1.1<1/3 ∧ 0<u.1.2 ∧ 0<theta u.1:=by
  obtain ⟨z,he,hz⟩:=h.entry
  rw [he];exact ⟨hz.well.mode.2.2.1,hz.well.bound.1.2.1,hz.well.mode.2.1,hz.well.bound.1.2.2.2⟩

end Chambers.Sct.Jump.Reed
