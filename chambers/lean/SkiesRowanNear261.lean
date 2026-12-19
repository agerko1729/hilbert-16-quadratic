import SkiesRowanWalk261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Rowan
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
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}
open Motion (col col_reg duration)
open Joint (loc)
open Yew (pull)
open Sycamore (Sequence Minimum yes Arc Weather bill Paid)
open Bautin.Sky.Press (V stem)
variable {a:Base→Plane} {z:Point} {k:Base} {d e:ℝ}

theorem last_slope (hs:AnalyticAt ℝ a (base p))
    (hc:Cross p (a (base p)) x) (hv:(loc p x,y)∈closure (yes v f b p a)):
    deriv (δ p.field (a (base p))) x≤0:=by
  have hD:AnalyticAt ℝ (gapD p a) (loc p x):=(regular_ray (fit_reg p).contDiffAt.analyticAt hs hc.ray hc.zero).1
  by_contra! he
  have hl:0<col (gapD p a) rad (loc p x):=he.trans_eq (Ascend.radial hD.differentiableAt)
  have hh:∀ᶠz in 𝓝 (loc p x,y),z∉yes v f b p a:=by
    filter_upwards [continuousAt_fst.eventually hD.eventually_analyticAt,
      continuousAt_fst.eventually ((col_reg hD rad).continuousAt.eventually_const_lt hl)] with z hz hh hv
    have he:=Ascend.radial hz.differentiableAt
    exact (hv.2.2.not_ge (he.symm ▸ hh.le))
  exact (mem_closure_iff_frequently.mp hv) hh
theorem points (h:Plot p (a (base p))) (hs:AnalyticAt ℝ a (base p))
    (he:∀ᶠu in 𝓝 (base p),(fit p u).field.eval (a u)=0)
    (hc:Cross p (a (base p)) x) (ht:p.field.trace (a (base p))<0):
    ∀ᶠu in 𝓝 (base p),0<(fit p u).A∧0<(fit p u).β∧(fit p u).field.eval (a u)=0∧0<(a u).2∧
      (fit p u).field.trace (a u)<0∧side (fit p u) false:=by
  have hp:=h.a
  have ht':ContinuousAt (fun z:Base=>tr (model (fit p z)) (a z)) (base p):=
    Zeros.tr_continuous.continuousAt.comp (f:=fun u:Base=>(model (fit p u),a u)) ((fit_cont p).continuousAt.prodMk hs.continuousAt)
  obtain ⟨y,hy,hv⟩:=h.opens
  have hw:ContinuousAt (fun u:Base=>well (fit p u) y) (base p):=
    (well_reg p).continuous.continuousAt.comp (f:=fun u:Base=>(u,y)) (continuousAt_id.prodMk continuousAt_const)
  have hN:∀ᶠu in 𝓝 (base p),0<(fit p u).A∧0<(fit p u).β∧(fit p u).field.eval (a u)=0∧0<(a u).2∧
      (fit p u).field.trace (a u)<0∧side (fit p u) false:=by
    have hA:∀ᶠu in 𝓝 (base p),0<u.1:= continuousAt_fst.eventually_const_lt hp.pos
    filter_upwards [hA,(beta_cont p (base p) hp.pos).eventually_const_lt
      (hp.theta.trans hp.back),he,hs.continuousAt.snd.eventually_const_lt h.pos,ht'.eventually_lt_const ((Ascend.trace p (a (base p))).symm.trans_lt ht),
      hw.eventually_lt_const hv] with u hu hb he hm ht hw
    exact ⟨hu,hb,he,hm,(Ascend.trace (fit p u) (a u)).trans_lt ht,y,hy,hw⟩
  exact hN
theorem near (h:Plot p (a (base p))) (hs:AnalyticAt ℝ a (base p))
    (he:∀ᶠu in 𝓝 (base p),(fit p u).field.eval (a u)=0)
    (hc:Cross p (a (base p)) x) (ht:p.field.trace (a (base p))<0):
    ∀ᶠz in 𝓝 (loc p x),gapD p a z=0→col (gapD p a) rad z<0→
      Plot (fit p z.2) (a z.2) ∧∃I J,Banked (fit p z.2) (a z.2) I J:=by
  have hp:=h.a
  have hD:=regular_ray (v:=base p) (g:=fit p) (a:=a) (fit_reg p).contDiffAt.analyticAt hs hc.ray hc.zero
  have hN:=points h hs he hc ht
  filter_upwards [hD.1.eventually_analyticAt,hD.2,continuousAt_snd.eventually hN] with z hz hr hN hd hl
  obtain ⟨hu,hb,he,hm,ht,hw⟩:=hN
  have hC:Cross (fit p z.2) (a z.2) z.1:=⟨he,hm,hr,sub_eq_zero.mp hd⟩
  have hl:deriv (δ (fit p z.2).field (a z.2)) z.1<0:=(Ascend.radial hz.differentiableAt).trans_lt hl
  have ha:=Sycamore.emerge (p:=fit p z.2) ⟨hu,h.q,hp.k_pos,h.C,hp.theta⟩ hb.le hC ht hl.le
  exact ⟨⟨ha,h.q,h.C,he,hm,hw⟩,Sycamore.banked hC ht hl⟩
end Chambers.Skies.Median.Haven.Rowan