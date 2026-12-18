import AscendWideMarks261
import AscendWideShape261
import AscendEnds261
import AscendMixedSafe261

/-! A greatest attainable damping-root coordinate in the closure
of a fixed triple chamber, with a lower cutoff on the y coefficient. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
variable {p : Params} {m : Plane} {E : ℝ}

theorem larger_fit (h : LargerSide p) {u : Base} (hu : 0<u.1) : LargerSide (fit p u) :=
  ⟨hu,h.left,h.right,h.contrast,h.theta⟩

def wideEligible (p : Params) (E : ℝ) : Set Base :=
  {u | p.A≤u.1 ∧ E≤u.2.1 ∧ JoinedIn U (model p) (model (fit p u)) ∧
    0≤(fit p u).β ∧ ∃ b, Nonempty (Stack (fit p u) b)}

theorem compact_wideEligible (h : LargerSide p) : closure (wideEligible p E)⊆lift p '' fullBody p E := by
  apply closure_minimal _ ((compact_fullBody p E).image (lift_cont p)).isClosed
  rintro u ⟨ha,he,_,hβ,m,⟨s⟩⟩
  obtain ⟨_,hb⟩ := s.full_box (larger_fit h (h.pos.trans_le ha)) hβ
  exact hb.inside ha he

structure WideLast (p : Params) (E : ℝ) where
  u : Base
  src : Plane
  B : FourCycles.Positive.Profile
  initial : p.A≤u.1
  barrier : E≤u.2.1
  range : LargerSide (fit p u)
  box : FullBox (fit p u) B
  left : Short (fit p u)
  zero : (fit p u).field.eval src=0
  above : u.1≤src.2
  greatest : ∀ v∈wideEligible p E, v.1≤u.1
  v : ℕ → Base
  a : ℕ → Plane
  fields : Tendsto v atTop (𝓝 u)
  marks : Tendsto a atTop (𝓝 src)
  members : ∀ n,v n∈wideEligible p E
  nests : ∀ n, Stack (fit p (v n)) (a n)

theorem wide_maximize (h : LargerSide p) (s : Stack p m) (hβ : 0≤p.β) (hf : model p∈U)
    (he : E≤p.e) : Nonempty (WideLast p E) := by
  have hh : base p∈wideEligible p E := ⟨le_rfl,he,JoinedIn.refl hf,hβ,m,⟨s⟩⟩
  have hc := ((compact_fullBody p E).image (lift_cont p)).of_isClosed_subset isClosed_closure (compact_wideEligible h)
  obtain ⟨u,hu,hmax⟩ := hc.exists_isMaxOn ⟨base p,subset_closure hh⟩ continuous_fst.continuousOn
  have hv : p.A≤u.1 := hmax (subset_closure hh)
  have hq := larger_fit h (h.pos.trans_le hv)
  obtain ⟨b,hb⟩ := s.full_box h hβ
  obtain ⟨B,hB⟩ := hb.decode (compact_wideEligible h hu)
  obtain ⟨v,hv',ht⟩ := mem_closure_iff_seq_limit.mp hu
  have he' : E≤u.2.1 := ge_of_tendsto ht.snd_nhds.fst_nhds (Eventually.of_forall (fun n => (hv' n).2.1))
  choose a ha using fun n => (hv' n).2.2.2.2
  let w (n : ℕ) := (ha n).some
  obtain ⟨z,φ,hφ,hz⟩ := mark_subseq ht hq.infinity (fun n => (w n).low.zero)
  have hy := ht.comp hφ.tendsto_atTop
  obtain ⟨hl,hz',hg⟩ := projection_larger hB hq hy hz
    (fun n => larger_fit h (h.pos.trans_le (hv' (φ n)).1)) (fun n => (hv' (φ n)).2.2.2.1) (fun n => w (φ n))
  exact ⟨⟨u,z,B,hv,he',hq,hB,hl,hz',hg,fun _ hr => hmax (subset_closure hr),v ∘ φ,a ∘ φ,
    hy,hz,fun n => hv' (φ n),fun n => w (φ n)⟩⟩

end Chambers.Ascend
