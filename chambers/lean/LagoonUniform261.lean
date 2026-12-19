import LagoonAir261

/-! Uniform projective pressure for the radial sectors of
    a quartet. The proof permits both angular profiles. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Wheel Cut
variable {P:Base} {l:ℝ} {B:Plane}
theorem Air.sector_capture (h:Air P) (he:Pass P B l):
    ∀ᶠ w:Base×Base×ℝ in 𝓝 (P,E B,0),0<w.2.2 → Sectorial w.1 → (∃ K, Guard w.1.W K) →
      crossing (w.1+w.2.2 • w.2.1) :=by
  obtain ⟨V,hv,hi,hj⟩:=h.out he
  let T:=insert ((1,0):Plane) (sky P)
  have hT:IsCompact T:=(sky_compact h.high).insert _
  have hn:0∉T:=fun h₀=>by
    rcases h₀ with hp|hp
    · simpa using congrArg Prod.fst hp
    exact sky_clear h.merit hp
  have hd:∀x∈T,ContDiffAt ℝ 1 V x:=by
    rintro x (rfl|hx)
    · exact hi
    exact (hj _ hx).1
  obtain ⟨U,S,hu,hU⟩:=Cover.localize hT hn hd
  have hr:∀x∈sky P,checked P (E B) U x:=by
    intro x hx
    have hv:=hU x (mem_insert_of_mem _ hx)
    obtain ⟨h₁,h₂⟩:=hj x hx
    refine ⟨h₁.congr_of_eventuallyEq hv,?_⟩
    rw [stage_reaction,hv.self_of_nhds,hv.fderiv_eq,←stage_reaction];exact h₂
  have ha:=uniform_pair hu h ((hU (1,0) (mem_insert ..)).self_of_nhds.symm ▸ hv) hr
  have ht:Tendsto (fun w:Base×Base×ℝ=>(w.1,w.2,(0:ℝ))) (𝓝 (P,E B,0)) (𝓝 (P,stage (E B))):=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto _
  filter_upwards [ht.eventually ha] with w hw hp hr hx
  obtain ⟨K,hg⟩:=hx
  obtain ⟨hh,hl⟩:=hw hp hr K hg
  have he:fnew w.1 (w.2,0)=(w.1+w.2.2 • w.2.1).W:=by ext i;fin_cases i <;>simp [fnew,fresh,bias]
  change Armored w.1 _ (fnew w.1 (w.2,0)) _ _ at hh
  rw [he] at hh
  exact armored_crossing hh hg hr hp hl
end Chambers.Sct.Hold
