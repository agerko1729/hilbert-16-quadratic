import BeaconPilot261
import MarinaPort261
import JettyStable261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
structure Unit (p:Params) (m:Plane) (x:ℝ):Prop extends Cross p m x where
  flat:deriv (δ p m) x=0
namespace Unit
variable (h:Unit p m x)
include h
theorem good:m∈p.field.good:=enclosed_good h.toCross.surrounds h.zero
theorem one:deriv (rayReturn p.field m) x=1:=by
  have he:=h.flat
  rw [δ,delta_eq h.ray h.zero,sub_eq_zero] at he
  exact he
theorem neutral:Chambers.neutral (model p):=by
  apply (Return.neutral_iff_return _).mpr
  rw [model_field]
  obtain ⟨G,_,hr⟩:=h.ray.orbit h.zero h.fix
  exact ⟨G,_,_,hr,h.one⟩
theorem least (hp:LeastSide p) (ht:p.field.trace m<0):LeastBounds p:=by
  have hm:m∈p.field.marks:=⟨_,strong_orbit h.toCross.periodic h.zero (horiz p) ht.ne h.toCross.surrounds⟩
  have hα:0<p.α:=by
    rcases Params.sign_of_upper_mark hp.hp h.pos hm with h|⟨h,_⟩|⟨h,_⟩
    · exact h.2
    · exact (ht.ne h).elim
    exact (ht.not_ge h.le).elim
  have hn : p.q≠ -1 := by linarith [hp.left]
  have hc : 1+2*p.q≠0 := by linarith [hp.left]
  obtain ⟨_,_,hb,hl,hs,_⟩ := ChamberNegative.sink_single hp.pos hp.right hn hc hα hp.theta.le
    h.zero h.pos h.ray.pos h.toCross.hit h.one.le
  obtain ⟨hi,hu⟩ := ChamberNegative.sink_quantitative hp.pos hp.right hn hc hα hp.theta.le
    h.zero h.pos h.ray.pos h.toCross.hit h.one.le
  exact ⟨hp,hα,hb,hl,hs,hi,hu⟩
end Unit
theorem find (hr:Corners.Room (model p) m) (hy:0<m.2) (hn:neutral (model p)):
    ∃x,Unit p m x:=by
  by_contra! hh
  apply Capture.nonneutral_of_hyperbolic (g:=model p) _ hn
  intro G hg
  have hs:=hr.surround hg
  have he:= (evalu ..).trans hr.zero
  rw [model_field] at hg ⊢
  obtain ⟨u,_,hu,hv⟩:=launches hg hs
  have hc:Cross p m (u true):=⟨he,hy,disk_return hg hs he (horiz p) hu (hv true) _ ⟨hu,le_rfl⟩,
    periodic_fixed hg hs he (horiz p) hu (hv true)⟩
  obtain ⟨Γ,hΓ,hP⟩:=hc.ray.orbit he hc.fix
  have hmem:launch m (u true)∈Γ∩markRay m:=hΓ.symm ▸ mem_singleton _
  rw [hg.eq_of_mem hP.periodic (hv true) hmem.1]
  exact ⟨_,_,hP,fun hd=>hh _ ⟨hc,by rw [δ,delta_eq hc.ray he,hd,sub_self]⟩⟩

theorem dip (w:Cross p m x) (ht:p.field.trace m<0) (hd:deriv (δ p m) x<0):∃ L I J,Curl p m L I J:=by
  obtain ⟨L,R,hL,hl,hr,hleft,_,hret⟩:=sink_window w ht w.ray.pos le_rfl
  have hj:=eventually_nhdsWithin_sign_eq_of_deriv_neg hd (sub_eq_zero.mpr w.fix)
  obtain ⟨I,hI,hup⟩:=((show ∀ᶠ t in 𝓝[<] x,t∈Ioo L x from Ioo_mem_nhdsLT hl).and (hj.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨J,hJ,hdown⟩:=((show ∀ᶠ t in 𝓝[>] x,t∈Ioo x R from Ioo_mem_nhdsGT hr).and (hj.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨L,I,J,w.zero,w.pos,ht,hI.1,hI.2.trans hJ.1,
    fun _ h=>hret _ ⟨hL.trans_le h.1,h.2.trans hJ.2.le⟩,hleft,sign_eq_one_iff.mp (hup.trans (sign_pos (sub_pos.mpr hI.2))),
    sign_eq_neg_one_iff.mp (hdown.trans (sign_neg (sub_neg.mpr hJ.1)))⟩
theorem more (w:Curl p m L I J):2≤(p.field.nest m).encard:=by
  obtain ⟨x,hx,h,_⟩:=w.first
  obtain ⟨y,hy,k,_⟩:=w.second
  have hxy:{x,y}⊆hits p.field m:=pair_subset_iff.mpr ⟨⟨h.ray,sub_eq_zero.mpr h.fix⟩,⟨k.ray,sub_eq_zero.mpr k.fix⟩⟩
  rw [←encard_pair (hx.2.trans hy.1).ne]
  exact (encard_mono hxy).trans (hit_count w.good (horiz p) w.sink.ne)

end Chambers.Quay
