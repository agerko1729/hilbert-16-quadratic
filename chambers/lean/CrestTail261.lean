import CrestShare261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Crest
open FourCycles (Params)
open FourCycles.Confinement (slope slope_deriv c₁ c₂ det_eq)
open Ascend.Basin (Area Patch code form)
variable {p:Params} {y u:ℝ}
namespace Below
variable {m:Plane}
variable {q a c:ℝ}

def value (p:Params) (a c u y:ℝ):=(1+y)*y^p.q*((y-p.A)*diff p a c u y+c*extra p u)
def sum (p:Params) (a c u y:ℝ):=(1+y)*y^p.q*((y-p.A)*(y^p.q*(y^a-u^a))+
  c*(u-y)*((y-p.A)*scale p u y+extra p u))
theorem form_eq (p:Params) (a c u y:ℝ):sum p a c u y=(u-y)*value p a c u y:=by
  unfold sum value diff
  rw [share_id];ring
namespace Rate
variable (h:Rate p a c u)
include h
theorem residue:0≤c*extra p u:=by
  exact mul_nonneg h.price.le (div_nonneg (mul_nonneg h.region.alpha h.region.pos.le) (sub_nonneg.mpr h.tip.le))
theorem value_sign (hy:0<y) (hu:y<u):0<sum p a c u y ∨ (sum p a c u y=0 ∧ y=p.A ∧ p.α=0):=by
  rw [form_eq]
  by_cases hr:y=p.A
  · unfold value
    rw [hr,sub_self,zero_mul,zero_add]
    rcases h.region.alpha.eq_or_lt with he|he
    · right;simp [extra,←he]
    left
    have hid:=h.price
    have hp:=h.region.pos
    have hh:=sub_pos.mpr h.tip
    unfold extra;positivity
  left
  have hh:0<(y-p.A)*diff p a c u y:=by
    rcases lt_or_gt_of_ne hr with he|he
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr he)
        ((h.up' ⟨hy,hu⟩ ⟨h.region.pos,h.tip⟩ he).trans_eq h.even)
    exact mul_pos (sub_pos.mpr he) (h.even.symm.trans_lt (h.up' ⟨h.region.pos,h.tip⟩ ⟨hy,hu⟩ he))
  exact mul_pos (sub_pos.mpr hu) (mul_pos (by positivity) (add_pos_of_pos_of_nonneg hh h.residue))
omit h in
theorem last:sum p a c u u=0:=by rw [form_eq,sub_self,zero_mul]
theorem rate:deriv (sum p a c u) u<0:=by
  have hh:=h.region.pos.trans h.tip
  have hd:0<value p a c u u:=mul_pos (by positivity)
    (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h.tip) h.top) h.residue)
  have hf:DifferentiableAt ℝ (value p a c u) u:=by
    have hv:ContDiffAt ℝ 1 (diff p a c u) u:=
      (contDiffAt_const.mul ((regular hh hh).of_le (by norm_num))).sub (share_reg hh hh)
    have hv':ContDiffAt ℝ 1 (value p a c u) u:=
      ((contDiffAt_const.add contDiffAt_id).mul ((power_reg _ hh).of_le (by norm_num))).mul
      (((contDiffAt_id.sub contDiffAt_const).mul hv).add contDiffAt_const)
    exact hv'.differentiableAt (by norm_num)
  have hg:HasDerivAt (sum p a c u) (-value p a c u u) u:=by
    rw [show sum p a c u=fun y=>(u-y)*value p a c u y by funext y;exact form_eq ..]
    simpa using! ((hasDerivAt_id u).const_sub u).fun_mul hf.hasDerivAt
  rw [hg.deriv];exact neg_neg_of_pos hd
theorem fine (hy:0<y):ContDiffAt ℝ 2 (sum p a c u) y:=by
  have he:=power_reg p.q hy
  have ha:=power_reg a hy
  have hg:=regular (p:=p) hy (h.region.pos.trans h.tip)
  exact ((contDiffAt_const.add contDiffAt_id).mul he).mul
    (((contDiffAt_id.sub contDiffAt_const).mul (he.mul (ha.sub contDiffAt_const))).add
    ((contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).mul
      (((contDiffAt_id.sub contDiffAt_const).mul hg).add contDiffAt_const)))
end Rate
end Below
end Chambers.Crest