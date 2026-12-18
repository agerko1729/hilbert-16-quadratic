import SctGlideWall261
import SctBendEnd261

/-! On the signed-sink side all one-cycle chambers
    reaching a controlled weak mark merge into
    the matched chamber. No exclusion on the
    weak coefficients or damping ratio is needed. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
open Chambers.Affine
open Node.Elliptic (Related)
variable {P : Base} {f : Coeff} {t : ℝ}

theorem Loose.absorb (v : P.Loose) (hz : P.z<0) (he : Related f P.W ∧ Constrict.Stored P.W)
    (ho : (field f).cycles.encard=1) : negativeAccess f:=by
  rcases lt_or_ge (Glide.N P) 0 with hn|hn
  · exact v.cross hz he (v.small (by unfold Glide.N at hn;linarith only [hn]))
  rcases lt_trichotomy P.first 0 with hp|hp|hp
  · exact v.finish hz hp he
  · exact (Glide.Wall.of_loose v hz hn hp).own ⟨he.1,v.gap,he.2⟩ ho
  obtain ⟨t,ht,hf,hv⟩ := v.slope_target hz (v.peg_sign hz he.2.trap)
  have hi : StrictAntiOn (fun x => (P.along x).first) (Icc P.z t) := by
    intro x hx y hy hh
    have h := descending (fun u hu => hv u (Ioo_subset_Icc_self hu)) hx hy hh
    change SecWeak.ell P.a P.b P.h (P.height y)<SecWeak.ell P.a P.b P.h (P.height x)
    unfold SecWeak.ell
    linarith only [mul_lt_mul_of_pos_left h (show 0<P.a+3*P.b by linarith only [v.gap.1,v.gap.bpos])]
  have hc := cont_first.comp P.cont_along
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' ht.1.le hc.continuousOn
    (show 0∈Icc ((P.along t).first) ((P.along P.z).first) from ⟨hf.le,by rw [v.along];exact hp.le⟩)
  change (P.along s).first=0 at hs'
  have hzs : P.z<s:=hs.1.lt_of_ne (by rintro rfl;rw [v.along] at hs';exact hp.ne' hs')
  have hk {u : ℝ} (hu : u∈Icc P.z t) : (P.along u).Loose := ⟨v.gap,P.zero_at _,hv _ hu⟩
  apply (Glide.Wall.of_loose (hk hs) (hs.2.trans_lt ht.2) hn hs').closure _ ho
  have hA : Tendsto P.along (𝓝[<] s) (𝓝 (P.along s)):=(P.cont_along.tendsto _).mono_left nhdsWithin_le_nhds
  apply hA.frequently
  apply Eventually.frequently
  filter_upwards [show ∀ᶠ u in 𝓝[<] s,u∈Ioo P.z s from Ioo_mem_nhdsLT hzs] with u hu
  have hU : u∈Icc P.z t:=⟨hu.1.le,hu.2.le.trans hs.2⟩
  have hpos {x} (hx : x∈Icc P.z t) (e : x<s) : 0<(P.along x).first:=by
    rw [←hs'];exact hi hx hs e
  have hb : Related f (P.along u).W ∧ Constrict.Stored (P.along u).W:=by
    apply v.climb ⟨hu.1.le,hU.2.trans_lt ht.2⟩ (fun x hx=>hv _ ⟨hx.1,hx.2.trans hU.2⟩) _ he
    intro x hx
    have he : x∈Icc P.z t:=⟨hx.1,hx.2.trans hU.2⟩
    have hn : (P.along x).op.first<0:=by rw [op_first];exact neg_neg_of_pos (hpos he (hx.2.trans_lt hu.2))
    exact ((hk he).op.valid (neg_pos.mpr (he.2.trans_lt ht.2))).shallowAt hn.le (fun e=>hn.ne e.1)
  exact ⟨⟨hb.1,(hk hU).gap,hb.2⟩,hpos hU hu.2⟩

def obstructed (f : Coeff) := ∃ (P : Base) (t : ℝ),P.Loose ∧ P.z<0 ∧ t∈Ioo 0 (P.stop 0) ∧
    JoinedIn U f (P.F 0 t) ∧ sizes f 0=sizes (P.F 0 t) 0 ∧ P.index<1/3 ∧ ¬P.op.openBack ∧
    ∃ s∈Icc 0 t,¬OpenShallow (P.op.prepared (-s))
theorem backLow.dichotomy (h : backLow f) (ho : (field f).cycles.encard=1) :
    negativeAccess f ∨ obstructed f:=by
  obtain ⟨P,⟨v,hz,t,ht,hj,he⟩,hi,_⟩:=h
  by_cases hu : ∀ s∈Icc 0 t,OpenShallow (P.op.prepared (-s))
  · exact .inl (v.absorb hz (v.contract hz ht hu hj ho) ho)
  have hv : ¬P.op.openBack:=fun h=>hu (fun s hs=>(v.op.valid (neg_pos.mpr hz)).shallow h (neg_nonpos.mpr hs.1))
  push Not at hu
  exact .inr ⟨P,t,v,hz,ht,hj,he,hi,hv,hu⟩
end Chambers.Sct.Base

namespace Chambers.Sct
theorem singles_strong {x : Row} (hx : x∈singles) :
    Base.negativeAccess (reflect x) ∨ Base.obstructed (reflect x) := by
  rcases singles_low hx with h|h
  · exact .inl h
  obtain ⟨_,_,_,_,_,he⟩:=row_spec x hx.1
  exact h.dichotomy (congrArg Prod.fst (he.trans hx.2))
end Chambers.Sct
