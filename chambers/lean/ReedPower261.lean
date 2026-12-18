import ReedTheLimit261

/-! Tilt thresholds equivalent to the
    coercive moment bounds. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
namespace Power
open ChamberCoercive (X Large Higher)
variable {b:Plane} {A e D τ:ℝ}
def slope (b:Plane):=(1-b.1)*theta b/b.1-(b.2+(1+b.1)*(unitT b)^2)
def grow (b:Plane) (A:ℝ):=ChamberCoercive.U b.1 (X b.1 A)
def cost (b:Plane) (D τ A:ℝ):=(A-1)*slope b-D*grow b A/A^τ
def weight (v:Site):=ChamberCoercive.R (decode v).q (decode v).A (decode v).α (decode v).β (decode v).θ
def charge (τ:ℝ) (v:Site):=v.2.1^τ*weight v
def Open (b:Plane) (A:ℝ):=0<A ∧ 0<X b.1 A
theorem large (h:Large b.1 A):Open b A:=by
  have ha:0<A:=by linarith only [h.A0]
  refine ⟨ha,?_⟩
  unfold X ChamberCoercive.k
  nlinarith only [h.q1,h.A0,mul_pos ha (sub_pos.mpr h.q1)]
theorem Open.pos (h:Open b A):0<grow b A:=Real.rpow_pos_of_pos h.2 _
theorem Open.near (h:Open v.1 v.2.1):∀ᶠ w in 𝓝 v,Open w.1 w.2.1:=by
  have hh:Continuous (fun w:Site=>X w.1.1 w.2.1):=by unfold X ChamberCoercive.k;fun_prop
  exact (continuousAt_snd.fst.eventually_const_lt h.1).and (hh.continuousAt.eventually_const_lt h.2)
theorem Open.diff (h:Open b A) (D τ:ℝ):DifferentiableAt ℝ (cost b D τ) A:=by
  have ha:=h.1
  have hh:DifferentiableAt ℝ (X b.1) A:=by unfold X;fun_prop
  have hs:DifferentiableAt ℝ (grow b) A:=hh.rpow_const (.inl h.2.ne')
  have ht:DifferentiableAt ℝ (fun x:ℝ=>x^τ) A:=differentiableAt_id.rpow_const (.inl h.1.ne')
  unfold cost;fun_prop (disch:=positivity)

theorem connection (h:(decode v).indefinite):weight v=((v.2.1-1)*slope v.1-v.2.2.1)/grow v.1 v.2.1:=by
  have he:=total h
  unfold weight ChamberCoercive.R
  change (K v+(v.2.1-1)*(1-v.1.1)*theta v.1/v.1.1)/grow v.1 v.2.1=_
  rw [he]
  unfold slope unitT Params.t decode;dsimp only;ring

theorem diff (h:(decode v).indefinite) (ho:Open v.1 v.2.1) (D τ:ℝ):
    D-charge τ v=(v.2.2.1-cost v.1 D τ v.2.1)*(v.2.1^τ/grow v.1 v.2.1):=by
  have hm:=ho.pos
  have hp:=Real.rpow_pos_of_pos ho.1 τ
  rw [charge,connection h,cost];field_simp;ring
theorem compare (h:(decode v).indefinite) (ho:Open v.1 v.2.1):
    charge τ v≤D ↔ cost v.1 D τ v.2.1≤v.2.2.1:=by
  rw [←sub_nonneg,diff h ho,mul_nonneg_iff_of_pos_right (div_pos (Real.rpow_pos_of_pos ho.1 _) ho.pos),sub_nonneg]
theorem strict (h:(decode v).indefinite) (ho:Open v.1 v.2.1):
    charge τ v<D ↔ cost v.1 D τ v.2.1<v.2.2.1:=by
  rw [←sub_pos,diff h ho,mul_pos_iff_of_pos_right (div_pos (Real.rpow_pos_of_pos ho.1 _) ho.pos),sub_pos]

theorem bounded (k:Peak v a) (ha:0<(decode v).α) (hx:Unit a v x) (hw:Large v.1.1 v.2.1)
    (ht:0<τ) (hh:cost v.1 D τ v.2.1≤v.2.2.1):
    v.2.1≤(ChamberCoercive.C v.1.1*D/theta v.1)^(τ⁻¹):=by
  obtain ⟨G,hu,_,hr,h₁⟩:=locate k hx
  have hd:= (compare k.well.mode (large hw)).mpr hh
  have he:(v.2.1/(1:ℝ))^τ*weight v≤D:=by rw [div_one];exact hd
  have h:=ChamberCoercive.compact_bound hw k.well.bound.1.2.2.2 ha (beta_pos k) hr hu h₁ one_pos ht he
  rwa [one_mul] at h
end Power
end Chambers.Sct.Jump.Reed
