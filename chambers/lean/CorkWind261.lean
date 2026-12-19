import CorkNet261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing.Crew
open Basin
open Jump.Shoal (Two)
variable {a:Sheet} {r d:ℝ} (h:Crew a r)
include h
theorem face (hd:d∈Ico 0 (duration a)):Sct.Face (seek a r d 0):=by
  have hc:=h.side.good.2.2.2.1
  have ha:0<a.q*m a*a.u:=by unfold m C at *;linarith only [hc]
  have ht:=duration_small h.side hd.2
  apply horizontal (center a r d 0).1 <;>simp [seek] <;>linarith only [h.side.good.1.1,h.side.good.1.2,ha,hd.1,ht]
theorem loopless (hd:d∈Ioo 0 (endAt a r)) (hh:d<duration a) (hn:Bridge.dual (seek a r d 0)≠0)
    (ha:Sct.shallow (seek a r d 0)):port a r d∈U:=by
  apply h.walks hd
  apply reverse_avoids
  rw [port,reverse_twice]
  have hv:Fence.Crowd.Only (seek a r d 0) 0:=by
    intro p hp
    rcases station h.side hd.1.le hp.zero with he|he|he
    · exact he
    · exact ((h.away hd.1).none (he ▸ hp)).elim
    exact (he.not_ge hp.det.le).elim
  have ht:=h.trace hd.2
  rw [port,reverse_tr,neg_pos] at ht
  exact (Lagoon.face_thin (h.face ⟨hd.1.le,hh⟩) ha hn hv (center ..).1 ht).1
omit h in
theorem dual_fixed (a:Sheet) (r d:ℝ):Bridge.dual (seek a r d 0)=Bridge.dual (seek a r 0 0):=by
  simp [Bridge.dual,Bridge.larger,Node.Elliptic.key,seek]
theorem run (hj:JoinedIn U f (port a r 0)) (hs:Two f) (hk:¬snag f)
    (hn:Bridge.dual (seek a r 0 0)≠0) (hd:d∈Ico 0 (endAt a r)) (hu:d≤duration a):JoinedIn U f (port a r d):=by
  have hb:beam a r≠0:=by
    intro he;apply hn;unfold beam at he
    simp [Bridge.dual,Node.Elliptic.key,seek,he]
  have hc:=cruise a r
  apply hj.trans (Twin.interval hc hd.1 ?_)
  intro x hx;by_contra! he
  let W:=Icc 0 d ∩ (port a r) ⁻¹' Uᶜ
  have hW:IsCompact W:=isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (open_U.isClosed_compl.preimage hc)) inter_subset_left
  obtain ⟨z,⟨hz,hz'⟩,hm⟩:=hW.exists_isLeast ⟨x,hx,he⟩
  have hz₀:0<z:=hz.1.lt_of_ne (fun hh=>hz' (hh ▸ h.regular))
  have he:z<endAt a r:=hz.2.trans_lt hd.2
  have hv:z<duration a:=by
    rcases (hz.2.trans hu).eq_or_lt with hh|hh
    · subst z;exact (hz' (h.aligned hb he)).elim
    exact hh
  have hg:∀x∈Ico 0 z,port a r x∈U:=by
    intro x hx;by_contra! h₁;exact hx.2.not_ge (hm ⟨⟨hx.1,hx.2.le.trans hz.2⟩,h₁⟩)
  have hD(x:ℝ):Bridge.dual (seek a r x 0)≠0:=(dual_fixed ..).trans_ne hn
  apply hk
  refine caught (h.face ⟨hz₀.le,hv⟩) (mt (h.loopless ⟨hz₀,he⟩ hv (hD z)) hz') ?_ hs ?_
  · by_contra! hb;apply hz'
    exact h.walks ⟨hz₀,he⟩ (reverse_avoids (by rw [port,reverse_twice];exact hb))
  have hf:Continuous (fun x:ℝ=>seek a r x 0):=by
    apply continuous_pi;intro i;fin_cases i<;>simp [seek]<;>fun_prop
  apply ((hf.tendsto z).mono_left (nhdsWithin_le_nhds (s:=Iio z))).frequently
  apply Eventually.frequently
  filter_upwards [show ∀ᶠ u in 𝓝[<] z,u∈Ioo 0 z from Ioo_mem_nhdsLT hz₀] with u hu
  have hi:=hj.trans (Twin.interval hc hu.1.le (fun v hv=>hg _ ⟨hv.1,hv.2.trans_lt hu.2⟩))
  exact ⟨rfl,hD _,by simpa only [port,reverse_twice] using reverse_joins hi⟩
end Sheet.Bowing.Crew
end Chambers.Sct.Inlet
