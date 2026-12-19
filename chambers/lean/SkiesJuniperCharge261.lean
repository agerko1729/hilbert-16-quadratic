import SkiesJuniperLevy261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Juniper
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (pull mass)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}


open Holly (Span)


open ChamberWeakBound (X)
open Motion (Q)
open Sycamore (price bend velocity)
open Birch (slide damping)
variable {a:Base→Plane}

theorem charge (hp:Area p) (hq:0<p.q) (hs:AnalyticAt ℝ a (base p))
    (hc:Cross p (a (base p)) x) (ht:p.field.trace (a (base p))<0) (hd:deriv (Confinement.delta p.field (a (base p))) x=0)
    (hy:y∈Ioo (0:ℝ) 1) (hv:well p y<0):
    let D:=gapD p a
    let w:=loc p x
    ∃d>0,∃e>0,0<part p y+e*y-d∧col D (pull p d e) w=0∧
      (Q D w rad rad=0→Q D w rad (pull p d e)<0):=by
  let D:=gapD p a
  let w:=loc p x
  have h:=hp.mode hc ht hd.le
  have hf:=h.resolve_right (fun e=>hq.not_ge e.2.2.1.le)
  obtain ⟨hD,hr,hb,hi⟩:=Basin.action h rfl hs hc ht hd
  have hh:0<κ p:=div_pos ((div_pos_iff_of_pos_right (add_pos zero_lt_one hp.pos)).mp hf.2.2.1) hp.pos
  have hu:D w=0:=sub_eq_zero.mpr hc.fix
  obtain ⟨g⟩:=Joint.raw (p:=p) hs hc.pos hc.zero hc.ray hu
  obtain ⟨m,hm⟩:=g.regular hp.range
  have hE:0<col D shear w:=pushE hp hq hs hc hr
  let e:=levy D p w
  obtain ⟨hl,hv⟩:=Sycamore.price_high hm hp hq hh rfl hu hr hb hy hv
  have he:0<e 0:=levy_pos hh hb hE (hl.trans hv)
  have hQ (h₂:Q D w rad rad=0):Q D w rad (pull p 0 (e 0))<0:=by
    have ha : (a (base p)).2≠p.A := by
      have hv := (axis_zero hp hc.zero).2.2.2.2
      intro h'
      rw [h',Params.h,sub_self,zero_mul,zero_div] at hv
      exact ht.ne hv
    have hq : ChamberClock.admissible p := ⟨hp.pos,⟨hq,hp.right⟩,hf.2.2.1.ne'⟩
    obtain ⟨b⟩ := g.bundle hq hp.decrease.ne ha
    have hS : Restoration.slice (D ∘ Joint.chart p) 0=Confinement.delta p.field (a (base p)) := by
      funext t
      change gapD p a (Joint.chart p (t,0))=_
      rw [Joint.chart_zero,Joint.loc,gapD,original]
    have hv : iteratedDeriv 2 (Confinement.delta p.field (a (base p))) x=0 := by
      change iteratedDeriv 2 (fun t => D (t,base p)) x=0
      exact (radial_two hD).trans h₂
    obtain ⟨M,hM,hm,hQ⟩ := b.sink_moments hD (hS.symm ▸ hd) (hS.symm ▸ hv) hq hf hh
    have he:M=e 0:=(match_iff hh hE).mp (by rw [pivot_eq];exact hm)
    rw [←he,pivot_eq];exact hQ
  have hk:Continuous e:=by unfold e levy;fun_prop
  have hI:Continuous (fun d=>part p y+e d*y-d):=by fun_prop
  have hh':∀ᶠd in 𝓝 (0:ℝ),Q D w rad rad=0→Q D w rad (pull p d (e d))<0:=by
    by_cases hv:Q D w rad rad=0
    swap;exact Eventually.of_forall fun _ hj=>(hv hj).elim
    have hj:Continuous (fun d=>Q D w rad (pull p d (e d))):=by unfold Q Yew.pull Basin.compete;fun_prop
    exact (hj.continuousAt.eventually_lt_const (hQ hv)).mono (fun _ h _=>h)
  have hv:0<part p y+e 0*y-0:=by rw [sub_zero];exact add_pos hl (mul_pos he hy.1)
  have hs:∀ᶠd in 𝓝[>] (0:ℝ),0<d:=self_mem_nhdsWithin
  obtain ⟨d,hd,he,hl,hq⟩:=(hs.and (((hk.continuousAt.eventually_const_lt he).and
    ((hI.continuousAt.eventually_const_lt hv).and hh')).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨d,hd,e d,he,hl,(match_iff hh hE).mpr rfl,hq⟩
end Chambers.Skies.Median.Haven.Juniper