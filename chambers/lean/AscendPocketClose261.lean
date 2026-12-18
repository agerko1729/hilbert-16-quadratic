import AscendPocket261
import AscendBendPull261

/-! A field in the closure of an accessible saturated slice
remains in that slice if it retains the two interior signs
and neither mixed saddle connection occurs. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Flight)
variable {p : Params} {E : ℝ} {u : Base} {m : Plane} {L R : ℝ}

theorem pocket_closed (hp : LargerSide p) (ha : p.A≤u.1) (he : E≤u.2.1)
    (hc : ¬Nonempty (Flight (fit p u))) (hc' : ¬Nonempty (Flight (fit p u).flipped))
    (hw : Pocket (fit p u) m L R) (hu : u∈closure (wideEligible p E)) :
    u∈wideEligible p E := by
  have hq := larger_fit hp (hp.pos.trans_le ha)
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hu
  choose a ha' using fun n => (hv n).2.2.2.2
  let w (n : ℕ) := (ha' n).some
  have hq' (n : ℕ) := larger_fit hp (hp.pos.trans_le (hv n).1)
  have hb' (n : ℕ) := (hv n).2.2.2.1
  obtain ⟨B₀,hs⟩ := (w 0).full_box (hq' 0) (hb' 0)
  obtain ⟨z,φ,hφ,hz⟩ := mark_subseq ht hq.infinity (fun n => (w n).low.zero)
  have hy := ht.comp hφ.tendsto_atTop
  have hh := compact_wideEligible hp hu
  have hg : ∃ B, FullBox (fit p u) B := by
    obtain ⟨s,hs',he⟩ := hh
    obtain ⟨h₁,_,h₃,h₄,_,_,h₅⟩ := hs'
    have ha := hp.pos.trans_le h₁
    have hr := ha.trans_le h₃
    have h₂ : 0<s.2.2 := by nlinarith [show 0<FourCycles.One.index p from hs.idx]
    let a : FourCycles.Positive.Profile := { B₀ with
      A:=s.1,ρ:=s.2.1,S:=s.2.2,A_pos:=ha,ρ_pos:=hr,S_pos:=h₂ }
    rw [←he]
    have h' : FourCycles.Positive.Represents (fit p (lift p s)) a := by
      refine ⟨hs.q,rfl,?_⟩
      intro y
      rw [factors hp.hp s ha y,show -p.θ=a.u from hs.toRepresents.u_eq.symm]
    refine ⟨a,h',h₃,h₄,?_⟩
    split at h₅
    · rename_i hi
      exact .inl ⟨h',hi,h₅.1,h₃,h₄,h₅.2⟩
    · rename_i hi
      exact .inr ⟨le_of_not_gt hi,h₅⟩
  obtain ⟨B,hB⟩ := hg
  obtain ⟨hl,hz',hg⟩ := projection_larger hB hq hy hz
    (fun n => hq' (φ n)) (fun n => hb' (φ n)) (fun n => w (φ n))
  have heq : m=z := (hB.split_zero hq hl hz' hg hw.he).resolve_left hw.hy.not_gt
  subst z
  have hr : ∀ᶠ n in atTop, R<(w n).r := by
    filter_upwards [ht.eventually (hw.keep hq)] with n hn
    obtain ⟨b,hb⟩ := hn
    have hh := ((w n).larger_well (hq' n) (hb' n)).unique b hb.hy hb.he
    subst b
    exact hb.high _ (hq' n) (hb' n)
  have hf := ((fit_cont p).continuousAt.tendsto.comp hy).mono_left WideLast.tail_le
  obtain ⟨r,hr',hc''⟩ := roof_limit_ray hf (hz.mono_left WideLast.tail_le)
    hB hq hl hw.he hg hc (fun n => (w (φ n)).high)
  have hu := ge_of_tendsto hr' (((hφ.tendsto_atTop.eventually hr).mono (fun _ h => h.le)).filter_mono WideLast.tail_le)
  obtain ⟨t⟩ := hw.saturates hu (hc''.resolve_left (fun hh => hw.ht.ne' hh.2))
  have hU := t.full_regular hq hB.beta.le (fun h => hc' (t.only_back hq hB.beta.le h))
  obtain ⟨n,hn⟩ := (((fit_cont p).continuousAt.tendsto.comp ht).eventually (Duet.Hyper.near_join hU)).exists
  exact ⟨ha,he,(hv n).2.2.1.trans hn.symm,hB.beta.le,_,⟨t⟩⟩

end Chambers.Ascend
