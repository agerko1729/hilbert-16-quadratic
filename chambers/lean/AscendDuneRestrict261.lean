import AscendDuneRest261
import UnfoldGerm261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

namespace Restrict
open Hopf (Steps flip Mark displacement stable_test)
open FourCycles.Confinement (LyapOrder ZeroTrace)
open FourCycles.Confinement.Hopf (Bands outer_sign inner_sign near_good localNest band_birth)
variable {n : ℕ} {w : Mark} {s L : ℝ} {S : Set Mark}

def StepsIn (S : Set Mark) (s : ℝ) : ℕ → Mark → Prop
  | 0,w => Steps s 0 w ∧ w∈S
  | n+1,w => vel w.1 w.2 = 0 ∧ ZeroTrace (field w.1) w.2 ∧
      ∃ P : LyapOrder (field w.1) w.2 (2*(n+1)), 0 < P.c * flip s (n+1) ∧
        ∃ᶠ y in 𝓝 w, StepsIn S s n y
theorem StepsIn.tests (h : StepsIn S s n w) (hL : 0 < L) :
    ∃ᶠ y in 𝓝 w, StepsIn S s 0 y ∧ (y.2 ∈ (field y.1).good →
      (∀ x ∈ Ioo 0 L, FourCycles.Confinement.HasRay (field y.1) y.2 x) →
      ∃ r < L, Bands (displacement y) n (flip s n) r) := by
  induction n generalizing w L with
  | zero =>
    intro hn
    apply hn.self_of_nhds
    refine ⟨h,fun hg hr => ?_⟩
    have ht : 0 < (field w.1).trace w.2 * s := by rw [field_trace]; exact h.1.2
    obtain ⟨r,hb,hv⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 L from
      Ioo_mem_nhdsGT hL).and ((inner_sign hg ht).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨r,hb.2,Bands.start hb.1 (hv (hr _ hb))⟩
  | succ n ih =>
    obtain ⟨_,hz,P,hs,hh⟩ := h
    obtain ⟨r,hr,ht⟩ := stable_test P hz hs hL
    intro hn
    obtain ⟨V,hsub,ho,hv⟩ := mem_nhds_iff.mp (hn.and ht)
    obtain ⟨y,hy,hy'⟩ := (hh.and_eventually (ho.mem_nhds hv)).exists
    obtain ⟨z,⟨heq,hb⟩,hm⟩ := ((ih hy hr.1).and_eventually (ho.mem_nhds hy')).exists
    apply (hsub hm).1
    refine ⟨heq,fun hg hR => ?_⟩
    obtain ⟨t,ht,hB⟩ := hb hg (fun x hx => hR _ ⟨hx.1,hx.2.trans hr.2⟩)
    exact ⟨r,hr.2,hB.next ht ((hsub hm).2 heq.1.1)⟩

theorem StepsIn.splitting (h : StepsIn S s (n+1) w) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ y in 𝓝 w, StepsIn S s 0 y ∧ (↑(n+1):ℕ∞) ≤ (localNest (field y.1) y.2 ε).encard := by
  have h' := h
  obtain ⟨hz,ht,P,_,_⟩ := h'
  obtain ⟨L,hL,hb⟩ := band_birth P ht ((field_eval _ _).trans hz) hε
  have hd := (Hopf.params.tendsto w).eventually (hb.and (near_good ht))
  refine ((h.tests hL).and_eventually hd).mono ?_
  rintro y ⟨⟨he,hB⟩,ha,hg⟩
  have heq := (field_eval _ _).trans he.1.1
  obtain ⟨r,hr,hA⟩ := hB (hg heq) (ha heq).1
  exact ⟨he,(ha heq).2 _ hr _ hA⟩


theorem reaches (hh : StepsIn S s (n+1) (f,m)) (hc : Hopf.Clean f m) :
    ∃ᶠ w in 𝓝 (f,m), w∈S ∧ w∈Hopf.side s (n+1) := by
  obtain ⟨R,hR,hd⟩ := hc.forward (s:=s) hh.2.2.choose
  exact ((hh.splitting hR).and_eventually hd).mono fun _ hw=>⟨hw.1.1.2,hw.2 hw.1.1.1 hw.1.2⟩
end Restrict
end Chambers.Ascend.Dune
