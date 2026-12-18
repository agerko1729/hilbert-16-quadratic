import AscendSafe261
import AscendShape261

/-! A greatest attainable damping-root coordinate in the closure
of a fixed triple chamber, with a lower cutoff on the y coefficient. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
variable {p : Params} {m : Plane} {E : ℝ}

theorem fit_cont (p : Params) : Continuous (fun v => model (fit p v)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [model,fit] <;> fun_prop

theorem one_fit (h : OneSide p) {u : Base} (hu : 0<u.1) : OneSide (fit p u) :=
  ⟨hu,h.left,h.right,h.contrast⟩

def eligible (p : Params) (E : ℝ) : Set Base :=
  {u | p.A≤u.1 ∧ E≤u.2.1 ∧ JoinedIn U (model p) (model (fit p u)) ∧
    ∃ b, Nonempty (Stack (fit p u) b)}

theorem compact_eligible (h : OneSide p) : closure (eligible p E)⊆lift p '' body p E := by
  apply closure_minimal _ ((compact_body p E).image (lift_cont p)).isClosed
  rintro u ⟨ha,he,_,m,⟨s⟩⟩
  obtain ⟨_,_,_,_,hb,_⟩ := s.profile (one_fit h (h.pos.trans_le ha))
  exact hb.inside ha he

theorem mark_subseq {v : ℕ → Base} {a : ℕ → Plane} {u : Base} (hv : Tendsto v atTop (𝓝 u))
    (hh : ¬badInfinity (model (fit p u))) (he : ∀ n, (fit p (v n)).field.eval (a n)=0) :
    ∃ m : Plane, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 m) := by
  have hf : LeadingRegular (model (fit p u)) := by
    intro x hx he
    exact hh ⟨x,hx,by simp [ang,he],.inl he⟩
  obtain ⟨R,_,hR⟩ := Zeros.uniform_bound hf
  have hd := ((fit_cont p).continuousAt.tendsto.comp hv).eventually hR
  have hb : ∀ᶠ n in atTop, a n∈Metric.closedBall 0 R := by
    filter_upwards [hd] with n hn
    apply hn
    exact (evalu _ _).symm.trans (he n)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  let k (n : ℕ) := n+N
  have hk : StrictMono k := fun i j hij => Nat.add_lt_add_right hij N
  have hs (n : ℕ) : (a ∘ k) n∈Metric.closedBall 0 R := hN (k n) (Nat.le_add_left _ _)
  obtain ⟨x,_,φ,hφ,hl⟩ := (isCompact_closedBall (0:Plane) R).tendsto_subseq hs
  exact ⟨x,k ∘ φ,hk.comp hφ,hl⟩

structure Last (p : Params) (E : ℝ) where
  u : Base
  src : Plane
  B : FourCycles.Positive.Profile
  initial : p.A≤u.1
  barrier : E≤u.2.1
  range : OneSide (fit p u)
  box : Box (fit p u) B
  left : Short (fit p u)
  zero : (fit p u).field.eval src=0
  above : u.1≤src.2
  greatest : ∀ v∈eligible p E, v.1≤u.1
  v : ℕ → Base
  a : ℕ → Plane
  fields : Tendsto v atTop (𝓝 u)
  marks : Tendsto a atTop (𝓝 src)
  members : ∀ n,v n∈eligible p E
  nests : ∀ n, Stack (fit p (v n)) (a n)

theorem maximize (h : OneSide p) (s : Stack p m) (he : E≤p.e) : Nonempty (Last p E) := by
  have hh : base p∈eligible p E := ⟨le_rfl,he,JoinedIn.refl (s.regular h),m,⟨s⟩⟩
  have hc := ((compact_body p E).image (lift_cont p)).of_isClosed_subset isClosed_closure (compact_eligible h)
  obtain ⟨u,hu,hmax⟩ := hc.exists_isMaxOn ⟨base p,subset_closure hh⟩ continuous_fst.continuousOn
  have hv : p.A≤u.1 := hmax (subset_closure hh)
  have hq := one_fit h (h.pos.trans_le hv)
  obtain ⟨_,_,_,b,hb,_⟩ := s.profile h
  obtain ⟨B,hB⟩ := hb.decode (compact_eligible h hu)
  obtain ⟨v,hv',ht⟩ := mem_closure_iff_seq_limit.mp hu
  have he' : E≤u.2.1 := ge_of_tendsto ht.snd_nhds.fst_nhds (Eventually.of_forall (fun n => (hv' n).2.1))
  choose a ha using fun n => (hv' n).2.2.2
  let w (n : ℕ) := (ha n).some
  obtain ⟨z,φ,hφ,hz⟩ := mark_subseq ht hq.infinity (fun n => (w n).low.zero)
  have hy := ht.comp hφ.tendsto_atTop
  obtain ⟨hl,hz',hg⟩ := projection_strict hB hq hy hz
    (fun n => one_fit h (h.pos.trans_le (hv' (φ n)).1)) (fun n => w (φ n))
  exact ⟨⟨u,z,B,hv,he',hq,hB,hl,hz',hg,fun _ hr => hmax (subset_closure hr),v ∘ φ,a ∘ φ,
    hy,hz,fun n => hv' (φ n),fun n => w (φ n)⟩⟩

end Chambers.Ascend
