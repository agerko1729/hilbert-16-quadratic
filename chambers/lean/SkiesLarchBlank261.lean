import SkiesLarchZero261
import AscendValePoints261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Trine
open FourCycles.Confinement (Signed)
theorem Path.blank (h:Path v p) (hg:grade p≤0):h.r=0∧∀y,¬Cross p (vertex p) y:=by
  have hv(y)(hu:Cross p (vertex p) y):y<h.r:=by
    have hn:0<deriv (δ p.field (vertex p)) y:=lt_of_not_ge fun hn=>
      (Vale.Contact.grows ⟨_,hu,hn⟩ h.mark).not_ge hg
    obtain ⟨z,hz,hh⟩:=Duets.longer hu
    obtain ⟨R,hR,hr⟩:=((Wheel.rising_sign hn (sub_eq_zero.mpr hu.fix)).1.and (Ioo_mem_nhdsGT hz)).exists
    apply hr.1.trans_le (h.ceiling _ ?_)
    unfold Top;rw [model_field]
    exact ⟨hu.ray.pos.trans hr.1,fun t ht=>hh t ⟨ht.1,ht.2.trans hr.2.le⟩,hR⟩
  have he:=h.land.resolve_right (fun hu=>(hv _ hu).false)
  exact ⟨he,fun y hy=>hy.ray.pos.not_gt (he ▸ hv y hy)⟩
theorem Path.strong (h:Path v p) (hg:grade p=0):5<Focused.strength p:=by
  apply h.mark.strength.lt_of_ne
  intro hs
  have he:=(h.blank hg.le).1
  obtain ⟨P,hP⟩:=Vale.order_exists h.mark ⟨(Vale.grade_eq_zero h.mark).mp hg,hs.symm⟩
  have ht:=Vale.point_trace h.mark
  obtain ⟨H⟩:=ht.sectionFlow
  let u:=fun x:ℝ=>((FourCycles.Flow.coefficients (field (model p)),vertex p),x)
  have ha:Continuous u:=by unfold u;fun_prop
  have hx:=((ha.tendsto 0).eventually (Signed.physical H)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  have hy:=((ha.tendsto 0).eventually (FourCycles.Confinement.Hopf.hasRay H ht)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  have hr:∀ᶠr in 𝓝[>] (0:ℝ),HasRay (field (model p)) (vertex p) r ∧ 0<δ (field (model p)) (vertex p) r:=by
    filter_upwards [FourCycles.Confinement.Hopf.outer_sign P ht H,hx,hy,self_mem_nhdsWithin] with r hv hd ha hp
    simp only [u,FourCycles.Flow.field_coefficients] at hd ha
    have hz:=(field_eval _ _).trans (Vale.point_zero' h.mark)
    refine ⟨ha hz hp,?_⟩
    change 0<FourCycles.rayReturn _ _ r-r
    rw [hd hp hz]
    exact mul_pos hp (pos_of_mul_pos_left hv hP.le)
  obtain ⟨R,hR,hh⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  obtain ⟨s,hs,hs'⟩:=exists_between (show 0<R from hR)
  have hu:Top (model p) (vertex p) s:=⟨hs,fun _ hr=>(hh ⟨hr.1,hr.2.trans_lt hs'⟩).1,(hh ⟨hs,hs'⟩).2⟩
  exact hs.not_ge (he ▸ h.ceiling _ hu)
end Chambers.Skies.Median.Haven.Larch