import CrestStep261
import CrestShift261
import CrestGust261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
namespace Transfer
variable {U:Plane→ℝ} {α:ℝ}
variable {W:Plane→ℝ}
variable {b:ℝ→ℝ}
open Bautin (model)
variable {A B:ℝ→ℝ} {u y t:ℝ}
open Ascend (Base vertex)
open Ascend.Basin (Mark)
open Ascend.Basin.Vale (Pin wind straight steering)
variable {d:Base} {a:Patch→Plane} {i:ℝ}
open Ascend.Basin.Vale (Core Above Outer)
variable {c:ℝ}

theorem persist (ha:Pin p m a) (hp:p.saddleRange) (hm:m∈p.field.good) (hy:0<m.2):
    ∀ᶠ v in 𝓝 (code p),(form v).saddleRange ∧ a v∈(form v).field.good ∧ 0<(a v).2:=by
  have hb:=ha.smooth.continuousAt
  have hv:ContinuousAt (fun v:Patch=>(form v).k) (code p):=by unfold Params.k form;fun_prop
  have ht:ContinuousAt (fun v:Patch=>1+2*(form v).q) (code p):=by unfold form;fun_prop
  have hd:ContinuousAt (fun v:Patch=>(form v).field.trace (a v)^2) (code p):=by
    simp only [FourCycles.Field.trace,Params.field,FourCycles.Poly.dx,FourCycles.Poly.dy,form]
    fun_prop (disch:=assumption)
  have hf:ContinuousAt (fun v:Patch=>4*(form v).field.det (a v)) (code p):=by
    simp only [FourCycles.Field.det,Params.field,FourCycles.Poly.dx,FourCycles.Poly.dy,form]
    fun_prop (disch:=assumption)
  have hh:p.field.trace (a (code p))^2<4*p.field.det (a (code p)):=by rw [ha.point];exact hm.2
  have hi:0<(a (code p)).2:=by rw [ha.point];exact hy
  filter_upwards [continuousAt_snd.fst.eventually_const_lt hp.1,hv.eventually_ne hp.2.1,
    continuousAt_fst.fst.eventually_ne hp.2.2.1,ht.eventually_ne hp.2.2.2,ha.trueAt,
    hd.eventually_lt hf hh,hb.snd.eventually_const_lt hi] with v h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨⟨h₁,h₂,h₃,h₄⟩,⟨h₅,h₆⟩,h₇⟩
def advance (a:Patch→Plane) (J:ℝ) (w:Input):=∀ r≥J,Cross (form w.1.1) (a w.1.1) r → 0<w.2 →
  (form (step w)).field.trace (a (step w))<0 →
  Core (form (step w)) (a (step w)) J → Above (form (step w)) (a (step w)) J

theorem Raw.moves (w:Raw p m s d) (ha:Pin p m a) (h:Area p) (hc:0<p.C) (ht:Tip p s)
    (hm:m∈p.field.good) (hy:0<m.2) (hJ:Core p m J) (hs:p.field.trace m≤0)
    (hg:p.q<0 → 0≤Trident.G p):∀ᶠ v in 𝓝 (first p d),advance a J v:=by
  have hu:m.2<s.2:=(le_of_not_gt (fun hn=>hs.not_gt ((up_trace h hm.1 hy).mpr hn))).trans_lt ht.1
  have he:=Crest.safe h hc hm hy hJ.1 hs hg ht
  obtain ⟨B,hB⟩:=(w.toFormula ha hm.1 ht).works h.range hm hy hJ.1 ht hu he
  have hb:=B.beyond h.range hm hy hJ hu hB
  obtain ⟨b,hh⟩:=ht.pin h
  have hd:=change_scene (d:=d) ha hh
  have h₁:=persist ha h.range hm hy
  have h₂:Tendsto step (𝓝 (first p d)) (𝓝 (code p)):=by
    rw [show code p=step (first p d) from (step_base (code p,d)).symm]
    exact step_reg.continuous.continuousAt.tendsto
  have h₃:Tendsto (fun v:Input=>v.1.1) (𝓝 (first p d)) (𝓝 (code p)):=continuousAt_fst.fst.tendsto
  have h₄:∀ᶠ v in 𝓝 (code p),(a v).2<(b v).2:=ha.smooth.continuousAt.snd.eventually_lt
    hh.smooth.continuousAt.snd (by rw [ha.point,hh.point];exact hu)
  filter_upwards [hd.eventually hb,h₂.eventually h₁,h₃.eventually (h₁.and (hh.trueAt.and h₄))]
    with z hz hn hv r hr H ho ht hJ
  exact hz hv.1.1 hv.2.1 hv.2.2 r hr H ho _ _ hn.1 hn.2.1 hn.2.2 ht (delta_eq a z).symm hJ
end Transfer
end Chambers.Crest