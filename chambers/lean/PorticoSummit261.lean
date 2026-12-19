import PorticoGlade261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open Sct.Jump (Site F decode)
lemma Tie.tower (h:Tie f):∃u,Data.Tower u ∧ Branded (Data.model u) 0 ∧ Border f (Data.model u):=by
  obtain ⟨u,⟨he,hz,⟨a,k⟩,_⟩,hs⟩:=h
  obtain ⟨hv,hm⟩:=k.sound.toArea.at_vertex k.eval k.height (k.trace_eq.mpr hz)
  have hp:=mark_meter hm
  rw [hs,mul_zero,Hinge.Pier.measured hm] at hp
  have hf:Hopf.first (F u) (Ascend.vertex (decode u))=0:=(mul_eq_zero.mp hp).resolve_left (by have:=hm.freq_pos;positivity)
  have ht:tr (F u) (a u)=0:=(Ascend.trace ..).symm.trans (k.trace_eq.mpr hz)
  have hd:0<(jac (F u) (a u)).1.2:=by simpa [F,jac,Bautin.model] using k.height
  have hn:normal (F u)≠0:=by simp [normal,F,Bautin.model,Prod.ext_iff]
  obtain ⟨v,hv'⟩:=frame_weak k.room ht (mark_positive ht k.room.det hd) hn
  refine ⟨v,Banker.tower hm hf k.sound.dn k.room.low (hv ▸ hv'),?_,hv'.border (settled he k)⟩
  obtain ⟨M,s,hM,ht,hd⟩:=hv'
  exact ⟨_,s,M,_,hm,ht,hd,by simpa only [act_zero,zero_add] using hv⟩
namespace Hill
variable {u:Data}
def Cleared (f:Coeff) (u:Data):=Data.Tower u ∧ Border f (Data.model u) ∧ ¬circuit (Data.model u)
def Crest (f:Coeff) (u:Data):=Data.Tower u ∧ Border f (Data.model u) ∧ ¬neutral (Data.model u)
lemma limit (h:Data.Tower u) (ho:Solo f) (hn:¬Known f)
    (he:∃ᶠv in 𝓝 u,Cleared f v):Crest f u:=by
  have hi:∃ᶠk in 𝓝 (Data.model u),Compass.Threat k:=by
    intro hk
    obtain ⟨_,⟨h,hb,hc⟩,hv⟩:=(he.and_eventually ((Data.continuous.tendsto u).eventually (eventually_eventually_nhds.mpr hk))).exists
    exact threat h hc hb ho hn hv
  exact ⟨h,Border.closed (Data.continuous.tendsto u) (he.mono fun _ h=>h.2.1),clear h (Compass.burning h.hearth hi)⟩
lemma Crest.quill (h:Crest f u) (ho:Solo f) (hn:¬Known f):Local.Quill u:=
  ⟨h.1,h.1.low.lt_of_ne fun he=>hn (Horn h.1 he.symm h.2.1 ho h.2.2)⟩
end Hill
end Chambers.Portico
