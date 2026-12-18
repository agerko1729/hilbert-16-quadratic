import AscendPocketClose261

/-! A fixed drop of the horizontal constant is possible
along a dip with a positive later displacement. The outer
attractor cannot escape because neither side admits a
saddle connection at the end of a positive step. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
variable {p : Params} {E : ℝ}

def dips (p : Params) (v : Base) := ∃ m L R, Pocket (fit p v) m L R

theorem wide_open (hp : LargerSide p) {u : Base} (hu : u∈wideEligible p E) :
    ∀ᶠ v in 𝓝 u, p.A≤v.1 → E≤v.2.1 → v∈wideEligible p E := by
  obtain ⟨ha,he,hj,hb,m,⟨s⟩⟩ := hu
  have ht := s.open_wide (larger_fit hp (hp.pos.trans_le ha)) hb
  have ho := (fit_cont p).continuousAt.eventually (Duet.Hyper.near_join hj.target_mem)
  filter_upwards [ho,ht] with v ho ht ha he
  exact ⟨ha,he,hj.trans ho,ht⟩

namespace WideLast
variable (h : WideLast p E) (hp : LargerSide p) (hd : h.Dual)
include h hp hd

theorem dips_follow {T : ℝ} (ht : 0<T) (n : ℕ)
    (hf : ∀ t∈Ioc 0 T, dips p (dropJ (h.v n) t)) : dropJ (h.v n) T∈wideEligible p E := by
  let g := dropJ (h.v n)
  have hg : Continuous g := drop_cont.comp (continuous_const.prodMk continuous_id)
  let S := Icc 0 T ∩ g ⁻¹' wideEligible p E
  have hb : closure S⊆Icc 0 T := closure_minimal inter_subset_left isClosed_Icc
  have hc := isCompact_Icc.of_isClosed_subset isClosed_closure hb
  have hs : 0∈S := ⟨⟨le_rfl,ht.le⟩,by simpa [g] using h.members n⟩
  obtain ⟨b,hb',hm⟩ := hc.exists_isMaxOn ⟨_,subset_closure hs⟩ continuous_id.continuousOn
  obtain ⟨h₀,h₁⟩ := hb hb'
  have hclos : g b∈closure (wideEligible p E) :=
    closure_minimal (show S⊆g ⁻¹' closure (wideEligible p E) from fun _ h => subset_closure h.2) (isClosed_closure.preimage hg) hb'
  have hs' : g b∈wideEligible p E := by
    rcases h₀.eq_or_lt with rfl|h₀
    · exact hs.2
    obtain ⟨m,L,R,hw⟩ := hf b ⟨h₀,h₁⟩
    obtain ⟨hf,hb⟩ := h.drop_near hp hd n h₀
    exact pocket_closed hp (h.members n).1 (h.members n).2.1 hf hb hw hclos
  rcases h₁.eq_or_lt with e|hl
  · exact e ▸ hs'
  have hu : ∀ᶠ t in 𝓝 b, g t∈wideEligible p E := by
    filter_upwards [hg.continuousAt.eventually (wide_open hp hs')] with t ht
    exact ht (h.members n).1 (h.members n).2.1
  obtain ⟨t,ht,hs⟩ := ((show ∀ᶠ t in 𝓝[>] b, t∈Ioo b T from Ioo_mem_nhdsGT hl).and
    (hu.filter_mono nhdsWithin_le_nhds)).exists
  exact (ht.1.not_ge (hm (subset_closure ⟨⟨h₀.trans ht.1.le,ht.2.le⟩,hs⟩))).elim

theorem dips_stop {T : ℝ} (ht : 0<T) (hu : dips p (dropJ h.u T))
    (hf : ∀ᶠ n in (tail:Filter ℕ), ∀ t∈Ioc 0 T, dips p (dropJ (h.v n) t)) : False := by
  have hc := (drop_cont.tendsto (h.u,T)).comp (h.near.prodMk_nhds tendsto_const_nhds)
  have hv : dropJ h.u T∈closure (wideEligible p E) :=
    mem_closure_of_tendsto hc (hf.mono fun n hn => h.dips_follow hp hd ht n hn)
  obtain ⟨hf,hb⟩ := h.drop hp hd ht
  obtain ⟨m,L,R,hw⟩ := hu
  have hh := pocket_closed hp (u:=dropJ h.u T) h.initial h.barrier hf hb hw hv
  have hn := h.strict hp hh
  exact lt_irrefl h.u.1 hn

end WideLast
end Chambers.Ascend
