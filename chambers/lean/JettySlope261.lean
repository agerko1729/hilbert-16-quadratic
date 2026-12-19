import JettyBelt261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
variable {p:Params} {m:Plane} {L I J x y z t:ℝ}
namespace Curl
variable (w:Curl p m L I J)
include w
theorem first :∃ u∈Ioo L I,Cross p m u ∧ 0≤deriv (δ p m) u:=by
  obtain ⟨r,hr,hc,hs⟩:=w.lift w.li le_rfl w.ij.le w.left.le w.up.le
  have hv:δ p m r=0:=sub_eq_zero.mpr hc.fix
  refine ⟨r,⟨hr.1.lt_of_ne fun he=>w.left.ne (he.symm ▸ hv),hr.2.lt_of_ne fun he=>w.up.ne' (he ▸ hv)⟩,hc,hs⟩
theorem second :∃ u∈Ioo I J,Cross p m u ∧ deriv (δ p m) u≤0:=by
  obtain ⟨r,hr,hc,hs⟩:=w.drop w.ij w.li.le le_rfl w.up.le w.down.le
  have hv:δ p m r=0:=sub_eq_zero.mpr hc.fix
  exact ⟨r,⟨hr.1.lt_of_ne fun he=>w.up.ne' (he.symm ▸ hv),hr.2.lt_of_ne fun he=>w.down.ne (he ▸ hv)⟩,hc,hs⟩
theorem rise (h:Cross p m x) (hx:x∈Ioo L I):0≤deriv (δ p m) x:=by
  by_contra! hn
  have hv:δ p m x=0:=sub_eq_zero.mpr h.fix
  obtain ⟨u,hu,hu',hu''⟩:=w.lift hx.1 le_rfl (hx.2.trans w.ij).le w.left.le hv.ge
  obtain ⟨v,hh,hv',hv''⟩:=w.lift hx.2 hx.1.le w.ij.le hv.le w.up.le
  obtain ⟨a,ha,hc,_⟩:=w.second
  exact w.no_four hu' h hv' hc (hu.2.lt_of_ne fun he=>hn.not_ge (he ▸ hu''))
    (hh.1.lt_of_ne fun he=>hn.not_ge (he.symm ▸ hv'')) (hh.2.trans_lt ha.1)
theorem fall (h:Cross p m x) (hx:x∈Ioo I J):deriv (δ p m) x≤0:=by
  by_contra! hn
  have hv:δ p m x=0:=sub_eq_zero.mpr h.fix
  obtain ⟨u,hu,hu',hu''⟩:=w.drop hx.1 w.li.le hx.2.le w.up.le hv.le
  obtain ⟨v,hh,hv',hv''⟩:=w.drop hx.2 (w.li.trans hx.1).le le_rfl hv.ge w.down.le
  obtain ⟨a,ha,hc,_⟩:=w.first
  exact w.no_four hc hu' h hv' (ha.2.trans_le hu.1)
    (hu.2.lt_of_ne fun he=>hn.not_ge (he ▸ hu'')) (hh.1.lt_of_ne fun he=>hn.not_ge (he.symm ▸ hv''))
end Curl
end Chambers.Ascend.Basin