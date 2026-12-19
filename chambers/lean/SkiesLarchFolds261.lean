import SkiesLarchGorge261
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

open Chambers.Affine
theorem fold_right (h:Mark p) (hg:0<grade p) (hu:Cross p (vertex p) x)
    (hn:0≤deriv (δ p.field (vertex p)) x):∀ᶠs in 𝓝[>] x,0<δ p.field (vertex p) s:=by
  rcases hn.eq_or_lt with he|he
  · exact Vale.right_pos ((hu.ray.regular hu.zero).1.sub analyticAt_id) (sub_eq_zero.mpr hu.fix)
      he.symm (Vale.curve_positive h hg hu he.symm)
  exact (Wheel.rising_sign he (sub_eq_zero.mpr hu.fix)).1
theorem before_fold (h:Mark p) (hg:0<grade p) (hu:Cross p (vertex p) x)
    (hn:deriv (δ p.field (vertex p)) x=0) (hy:Vale.Core p (vertex p) y) (he:x<y):False:=by
  obtain ⟨R,hR,hr⟩:=((fold_right h hg hu hn.ge).and (Ioo_mem_nhdsGT he)).exists
  obtain ⟨L,hL,hl⟩:=Vale.up_test h hg hu.ray.pos
  have hs:Vale.Posts p (vertex p) L x R:=
    ⟨⟨hL.2,hr.1⟩,fun u hx=>hy.2.1 _ ⟨hL.1.trans_le hx.1,hx.2.trans hr.2.le⟩,hl,hR⟩
  obtain ⟨a,ha⟩:=Vale.pin h
  let d:= -Vale.wind p 1
  let F:=fun t=>Vale.forward d (code p) t
  have ht:Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (code p)):=by
    have hv:ContinuousAt F 0:=(Vale.forward_reg d (code p,0)).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    simpa only [F,Vale.start] using hv.tendsto.mono_left nhdsWithin_le_nhds
  have hw:∀ᶠt in 𝓝[>] (0:ℝ),Vale.echo a (x,F t)<0:=by
    have hz:Vale.echo a (x,code p)=0:=by simp only [Vale.echo,form_code,ha.point];exact sub_eq_zero.mpr hu.fix
    have hk:ContinuousAt (fun t:ℝ=>((x,code p),t)) 0:=by fun_prop
    filter_upwards [(hk.eventually (Vale.echo_fold h ha hu hg hn zero_le_one)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hT using (ht hT).trans_eq hz
  obtain ⟨t,⟨h₁,h₂,h₃⟩,hh⟩:=((ht.eventually ((hs.stay h.toArea.toIndex ha h.zero).and
    ((hy.stays h ha).and (Vale.bud_near h ha)))).and hw).exists
  obtain ⟨v,hv⟩:=h₃ ((Vale.depth_same ..).trans (Vale.depth_zero h))
  change δ (form (F t)).field (a (F t)) x<0 at hh
  rw [hv] at h₁ h₂ hh
  let u:=form (F t)
  have hu:Gorge (model u) (vertex u) L x R y:=by
    constructor
    · unfold Bare;rw [model_field];exact h₂
    · exact hL.1
    · exact hL.2
    · exact hr.1
    · exact hr.2
    · rw [model_field];exact h₁.low
    · rw [model_field];exact hh
    rw [model_field];exact h₁.high
  exact hu.weak ((evalu ..).symm.trans v.zero) ((Ascend.trace ..).symm.trans v.weak)
    (by rw [←field_det,model_field];exact v.positive) (by simp [Chart.Rect,model]) v.pos
end Chambers.Skies.Median.Haven.Larch