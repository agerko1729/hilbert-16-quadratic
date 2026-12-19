/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import TridentBound261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident
open FourCycles (Params Loop)
open ChamberFlightRadius (euclid)
open ChamberFlightPeriod (offset)
open Ascend.Basin (Area code form Patch Parcel)
variable {p:Params} {m:Plane} {r:ℝ}

open FourCycles Confinement
open ChamberFlightConvergence ChamberFlightRadius
open ChamberPeriodicLimit (Limit first)
variable {q:ℕ→Params} {a:ℕ→Plane} {Γ:ℕ→Orbit} {P:ℕ→ℝ→ℝ} {u:ℕ→ℝ}

theorem Sound.limits (h:Sound p m) (hr:Returns q a Γ false P u) (hb:Bounded p m)
    (hsrc:Tendsto a atTop (𝓝 m)) (hv:Tendsto (fun n=>code (q n)) atTop (𝓝 (code p)))
    (hF:ChamberPeriodicLimit.converges (fun n=>(q n).field) p.field):
    (p.field.trace m=0 ∧ Shrinks Γ m) ∨ ∃ D>0, RegularSubsequence q p Γ m false P u D:=by
  have hi:=hv.prodMk_nhds hsrc
  choose L hΓ hf _ using (fun n=>return_loop (hr.ret n))
  by_cases hd : ∃ D > 0, ∃ᶠ n in atTop, diameterPair (Γ n) D
  swap
  · have ht : p.field.trace m=0:=by
      by_contra he
      obtain ⟨d,hp,hsep⟩:=h.separate zero_lt_one
      have hw:∀ᶠ n in atTop,diameterPair (Γ n) d:=by
        filter_upwards [hi.eventually hsep] with n hn
        have hz:(L n).z 0∈Γ n:=(hΓ n) ▸ mem_range_self 0
        exact diameter_of_radius (hr.enclosed n) hz
          (hn (hr.mark n) _ (hr.ret n).periodic (fun he' => (he he').elim) _ hz)
      exact hd ⟨d,hp,hw.frequently⟩
    push Not at hd
    exact .inl ⟨ht,shrinks_of_small hsrc hr.enclosed hd⟩
  obtain ⟨D,hD,hd⟩:=hd
  refine .inr ⟨D,hD,?_⟩
  obtain ⟨B,T,hB,hh⟩:=hb D hD
  have hb : ∀ᶠ n in atTop, diameterPair (Γ n) D →
      range (L n).z ⊆ B ∧ (L n).T ≤ T := by
    filter_upwards [hi.eventually hh,hr.order] with n hh' ho hw
    exact hh' (L n) (P n) (u n) (hf n) ((hΓ n).symm ▸ hr.ret n) ho
      (hr.mark n) ((hΓ n).symm ▸ hr.enclosed n) ((hΓ n).symm ▸ hw)
  obtain ⟨ψ,hψ,hd'⟩ := extraction_of_frequently_atTop hd
  have ht : ∀ᶠ n in atTop, first (L (ψ n)) ∧ (L (ψ n)).T ≤ T ∧
      range (L (ψ n)).z ⊆ B ∧ diameterPair (range (L (ψ n)).z) D := by
    filter_upwards [hψ.tendsto_atTop.eventually hb] with n hn
    obtain ⟨hk,htt⟩ := hn (hd' n)
    exact ⟨hf _,htt,hk,(hΓ (ψ n)).symm ▸ hd' n⟩
  obtain ⟨U,φ,hc,hu,_,hk,hdiam⟩ := ChamberPeriodicLimit.compact_eventually
    (fun n => L (ψ n)) (hF.comp hψ.tendsto_atTop) hB hD ht
  let k := ψ ∘ φ
  have hl : Limit L U k := ⟨hψ.comp hc.mono,hc.period,hc.uniform,hc.derivative,hc.integral⟩
  have hmark := hl.encloses hF hsrc hr.mark
    (fun n => (hΓ n).symm ▸ hr.enclosed n)
  have hp : p.field.PeriodicOrbit (range U.z) := ⟨U.z,U.ode,U.moves,⟨U.T,U.pos,U.per⟩,rfl⟩
  obtain ⟨B'⟩ := Retention.section_exists hp
  have hm (n : ℕ) : deriv (P n) (u n) = Real.exp (divergenceIntegral (L n)) :=
    multiplier (hf n) ((hΓ n).symm ▸ hr.ret n)
  have hm' : Tendsto (fun n => deriv (P (k n)) (u (k n))) atTop (𝓝 (Real.exp (divergenceIntegral U))) := by
    simp_rw [hm]
    exact (Real.continuous_exp.tendsto _).comp hl.integral
  refine ⟨L,fun n=>⟨hΓ n,hf n⟩,U,k,⟨hl,hu,?_,hmark.1,hmark.2,⟨_,_,B'.return_at hp⟩,hm',
    le_of_tendsto hm' (hl.mono.tendsto_atTop.eventually hr.order)⟩,hdiam⟩
  obtain ⟨t⟩:=Saddle.nonempty_twoArcs_of_range h.pos h.bank.ne' U h.up hmark.2
  rintro _ ⟨v,rfl⟩
  exact t.pos v
end Chambers.Trident