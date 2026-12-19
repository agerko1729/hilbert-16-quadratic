import JettyOpening261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Wheel Lag Lift
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J d:ℝ} {z:ℝ→Space}
open Ascend.Basin (Area Patch code form)
open Ascend.Basin.Turn (central)
variable {p:Params} {r:ℝ}
open Ascend.Basin (Index δ)
open Ascend.Basin.Vale (Core Above Pin)
open FourCycles.One.Stable (Cross)
open Bautin (model)
variable {a:Patch→Plane}
open Ascend (Base)
open Crest.Transfer (Input step first advance)
variable {z:Patch} {e:Base}
def ClosedSide (a:Patch→Plane) (v:Patch) (J:ℝ):Prop:=
  ∀ᶠ w in 𝓝 v.2, ∀ r≥J,¬Cross (form (v.1,w)) (a (v.1,w)) r
theorem ClosedSide.now (h:ClosedSide a z J):∀ r≥J,¬Cross (form z) (a z) r:=
  h.self_of_nhds
theorem ClosedSide.safe (hv:ClosedSide a (code p) J) (h:Area p) (hm:m∈p.field.good) (hy:0<m.2)
    (hs:SimpleZeros (model p)) (ht:p.field.trace m<0) (hJ:Core p m J) (ha:Pin p m a):
    Safe (model p) m:=by
  apply Wheel.Safe.pull (Ascend.Basin.Turn.translate hm.1)
  rw [Affine.act_id,add_neg_cancel]
  intro K hK hS
  have hh:=opening h hm hy hs ht hJ (hK.guard (Ascend.Basin.rotor hm hy)
    ((FourCycles.good_det (Ascend.Basin.centered_focus hm)).trans_eq (field_det ..))) hS ha
  have hu:∀ᶠ d in 𝓝[>] (0:ℝ),∀ r≥J,¬Cross (crest p m d) (a (code (crest p m d))) r:=
    (((limit hm.1 h.pos).fst_nhds.snd_nhds).eventually hv).filter_mono nhdsWithin_le_nhds
  obtain ⟨d,⟨r,hr,he⟩,ht⟩:=(hh.and hu).exists
  exact ht r hr.le he
theorem ClosedSide.no_circuit (hv:ClosedSide a (code p) J) (h:Area p) (hc:0≤p.C) (hm:m∈p.field.good)
    (hy:0<m.2) (hs:SimpleZeros (model p)) (ht:p.field.trace m<0) (hJ:Core p m J) (ha:Pin p m a):
    ¬circuit (model p):=by
  intro hn
  obtain ⟨_,K,hK,hS⟩:=h.anchor hc hs hm.1 (FourCycles.good_det hm) hy hn
  exact hv.safe h hm hy hs ht hJ ha K hK hS
end Chambers.Jetty