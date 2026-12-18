import SpokeResponse261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Spoke
open Wheel Chambers.Affine
theorem In.calls {f : Coeff} {x : ℝ} (h : In f x) (hr : Rotor f) : Flank.Caller f 0 := by
  obtain ⟨g,K,h,_,he,hp⟩ := h
  filter_upwards [he.near h,hp.near h hr,hr.near] with k hk hs hf hz ht hd hi
  obtain ⟨G,hG,_,hu⟩ := h.pull_orbit (hf hz) hk (hs hz) ht hd hi
  exact ⟨hz,hd,.inr ⟨G,hG,hu⟩⟩

namespace Route
variable {L : Route} {s t x : ℝ} {K : Set Plane}
theorem Crossing.excludes (h : L.Crossing t x K) (hf : L.F t∈U) (hn : (sizes (L.F t) 0).2≤1)
    (ht : s<t) (hk : L.Ok s) : False := by
  have hc : Tendsto L.F (𝓝[<] t) (𝓝 (L.F t)) := (L.cont.tendsto _).mono_left nhdsWithin_le_nhds
  have hh := (hc.prodMk_nhds tendsto_const_nhds).eventually (Capture.mark_constant hf (L.rotor _ h.ht).base)
  have hu : ∀ᶠ u in 𝓝[<] t,u<t := self_mem_nhdsWithin
  obtain ⟨u,hu,hl,hv,hh⟩ := (hu.and (((eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds).and
    ((hc.eventually (Duet.Hyper.near_join hf)).and hh))).exists
  have hb := (hk.terminal h hl.le hu).double
  have he := (hh hb.rotor.base).symm.trans (hb.count hv.target_mem)
  rw [he] at hn;norm_num at hn
end Route
end Chambers.Spoke

namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair} {e : ℝ}
private theorem h₁ : (1:ℝ)^2=1 := by norm_num

theorem Rider.limit_lt (h : a.Rider e 1) : -a.β<e := by
  have he := h.source;rw [rate] at he;linarith only [he]

theorem Rider.limit_rotor (h : a.Rider e 1) : Rotor (a.turn 0) :=
  h.rotor (by rw [zero_sub];exact h.limit_lt.le) (a.axis_trace 0).ge

theorem Rider.calls (h : a.Rider e 1) : Flank.Caller (a.form (-a.β)) (1,0) := by
  have ht : -(a.β)-e<0 := sub_neg.mpr h.limit_lt
  have hr := h.rotor h.limit_lt.le (by simp [a.rate])
  obtain ⟨K,hK,_,hm⟩ := h.moved.1
  have hd := mark_index h.good h₁ e
  have hg := periodic_guard (h.rotor le_rfl h.source.le) hd hK.1 hm
  obtain ⟨x,_,hx⟩ := hg.peg
  have he := (Spoke.strict hr hg hK.1 hm hd hx (a.rail h.good h.skew h₁ e)
    (a.mark_shift h₁ (-a.β) e) ht.ne).2 ht
  have hv := he.calls hr
  exact Flank.Caller.frame (a.frame h₁ _) ((base h₁).symm ▸ hv)

theorem Rider.negative (h : a.Rider e 1) (ha : angularTag (a.form 0)=1) (hb : 0<a.β) : a.quantity<0 := by
  have hd : Chambers.delta (a.form 0)<0 := by
    change (if 0<Chambers.delta (a.form 0) then 3 else 1)=1 at ha
    split at ha
    · omega
    exact lt_of_le_of_ne (le_of_not_gt (by assumption)) h.delta
  exact (show Responsive a from ⟨h.toRailData,hd,hb,h.calls⟩).strict

end Chambers.Twin.Pair