import DuplexBridge261
import DuplexHue261
import SecRow261

/-! Detuning each same-source Hopf branch gives a one-cycle
representative, retaining the separating sign. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin
open Chambers.Affine
open Zeros (sources)
variable {a : Pair} {e v k A m r u : ℝ}

theorem Pair.RailData.sources (h : a.RailData) (he : |a.β|<e) :
    Zeros.sources (a.form e)={(1,0),(-1,0)} := by
  ext p
  simp only [mem_insert_iff,mem_singleton_iff]
  constructor
  · intro hp;exact h.marks hp.1 hp.2.1
  rintro (rfl|rfl) <;> exact ⟨a.root (by norm_num),a.regular_axis h.good (by norm_num),a.source he (by norm_num)⟩

theorem Pair.RailData.row (h : a.RailData) (he : |a.β|<e) (hu : a.form e∈U)
    (hd : angularTag (a.form e)=1) : profile (a.form e)=(1,2,2,0) := by
  have hh := (h.inf e).2
  obtain ⟨ha,hb⟩ := Zeros.profile_index hu
  have hk : (Zeros.sources (a.form e)).ncard=2 := by rw [h.sources he,ncard_pair (by norm_num)]
  have hs : (Zeros.sinks (a.form e)).ncard=0 := by omega
  have hv : (Zeros.saddles (a.form e)).ncard=2 := by omega
  simp [profile,Zeros.counts,hd,hk,hs,hv]

theorem Pair.RailData.color (h : a.RailData) (he : |a.β|<e) (ho : (field (a.form e)).cycles.Nonempty) :
    Color.shade (a.form e) ↔ 0<a.μ := by
  have hk : (Zeros.sources (a.form e)).ncard=2 := by rw [h.sources he,ncard_pair (by norm_num)]
  have hs : Color.candidate (a.form e) := ⟨(h.inf e).2,hk,ho⟩
  rw [Color.read hs (p:=(1,0)) (q:=(-1,0)) (by simp [h.sources he]) (by simp [h.sources he]) (by norm_num),Color.value]
  have h₁ := h.good.1
  have h₂ := h.good.2.1
  have hneg : -64*a.g*a.v^3<0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) h₁) (by positivity)
  exact ⟨fun hu => pos_of_mul_neg_right hu hneg.le,mul_neg_of_neg_of_pos hneg⟩

theorem Pair.RailData.detune (h : a.RailData)
    (hb : a.β<0) (hi : angularTag (a.form (-a.β))=1) (hf : Hopf.first (a.form (-a.β)) (1,0)<0) :
    ∃ e, |a.β|<e ∧ a.form e∈U ∧ sizes (a.form e) (1,0)=(1,1) ∧
      JoinedIn Branch.target (a.ride 1 e) (a.ride 1 (-a.β)) := by
  have ht := h.clean hi (by rw [a.rate];ring) (by rw [a.rate];linarith only [hb]) hf
  let N := fun e => (a.form e,((1,0):Plane))
  have hc : Continuous N := a.cont.prodMk continuous_const
  have hv := (hc.tendsto (-a.β)).eventually (ht.near (Hopf.cubic ht.zero ht.trace ht.positive hf.ne))
  have hh : ∀ᶠ t in 𝓝[>] (-a.β),a.form t∈U ∧ sizes (a.form t) (1,0)=(1,1) := by
    filter_upwards [hv.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t hv h'
    change -a.β<t at h'
    exact (hv (a.root (by norm_num))).2 (mul_neg_of_pos_of_neg (by change 0<tr (a.form t) (1,0);rw [a.rate];linarith only [h']) hf)
  obtain ⟨b,hb',hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  obtain ⟨e,ht',hu⟩ := exists_between (show -a.β < b from hb')
  have he : |a.β|<e := by rwa [abs_of_neg hb]
  obtain ⟨hU,hN⟩ := hs ⟨ht',hu⟩
  have ho : Pair.Rider a e 1 :=
    ⟨h,by norm_num,hU,a.source he (by norm_num),by rw [occupied_iff,hN];norm_num,by rw [hN],
      fun hu => by have hh := unique_of_equal (p:=(1,0)) (by rw [hN];rfl) hu;norm_num at hh⟩
  have hsolid : a.Solid e 1 := by
    intro t ht
    have h₀ := ht.2.1
    rw [a.rate] at h₀
    exact (hs ⟨by linarith only [h₀],ht.1.trans hu⟩).1
  obtain ⟨z,hz,hsk,hj⟩ := Branch.start_wall h hb hi hf
  exact ⟨e,he,hU,hN,ho.glides hsolid ht' (mul_pos zero_lt_one (a.source he (by norm_num))) hj.source_mem⟩
end Chambers.Twin