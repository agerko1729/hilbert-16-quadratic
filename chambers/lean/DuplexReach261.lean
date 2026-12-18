import DuplexStamp261

/-! Every two-nest field of degree zero belongs to these
classes. The remaining coverage problem has positive
leading degree. -/
open Set Function
noncomputable section
namespace Chambers.Dual.Tied
open Chambers.Affine
variable {s : ℝ} {x : Fields s}

def singles (s : ℝ) : Set (CenteredComponents s unequalCounts) :=
  {z | ∃u : Fields s, sizes u.val 0=(2,1) ∧ ConnectedComponents.mk u=z}

theorem lifts (s : ℝ) : subset s ⊆ singles s := by
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨i,hi⟩ := covers.mp hu
  exact ⟨u,congrArg Prod.snd (stamp hi).1,rfl⟩

theorem zero_degree (h : leadingTag x=0) : ConnectedComponents.mk x∈subset s := by
  have hs : s=1 ∨ s= -1 := by rw [←x.2.2.1];unfold sigma;split_ifs <;> simp
  rcases hs with rfl|rfl
  · by_cases ht : 0<test x
    · obtain ⟨y,hy,hq,hc⟩ := concrete none (s:=1) (by norm_num [picture,Dual.sign])
      have he := Binest.leading hq
      exact ⟨y,covers.mpr ⟨_,hy⟩,(Binest.one he h).mpr (iff_of_true (hc.mpr rfl) ht)⟩
    obtain ⟨y,hy,hq,hc⟩ := concrete (some (.high,false)) (s:=1) (by norm_num [picture,Dual.sign])
    have he := Binest.leading hq
    exact ⟨y,covers.mpr ⟨_,hy⟩,(Binest.one he h).mpr (iff_of_false (by simp [hc]) ht)⟩
  obtain ⟨y,hy,hq,_⟩ := concrete (some (.high,true)) (s:= -1) (by norm_num [picture,Dual.sign])
  exact ⟨y,covers.mpr ⟨_,hy⟩,Binest.three (Binest.leading hq) h⟩

theorem degree (x : Fields s) : leadingTag x=0 ∨ leadingTag x=2 := by
  obtain ⟨p,q,hp,hq,hn⟩ := Binest.twins_source x.2
  have ha (p : Plane) (hp : occupied x p) : p ∈ Zeros.sources x ∪ Zeros.sinks x := by
    obtain ⟨hz,hf⟩ := occupied_focus hp
    have hd : 0<det x p := by linarith only [hf,sq_nonneg (tr x p)]
    rcases lt_or_gt_of_ne (trace_ne_zero x.2.1 p hz hd) with ht|ht
    · exact .inr ⟨hz,hd,ht⟩
    exact .inl ⟨hz,hd,ht⟩
  have hfin := Zeros.finite (regular_of_mem x.2.1) (simple_of_mem x.2.1)
  have hu : (Zeros.sources x ∪ Zeros.sinks x).Finite := hfin.subset (fun z h => h.elim And.left And.left)
  have hh := ncard_le_ncard (pair_subset (ha p hp) (ha q hq)) hu
  rw [ncard_pair hn] at hh
  have hw := ncard_union_le (Zeros.sources x) (Zeros.sinks x)
  have ht := Zeros.profile_index x.2.1
  rcases leadingTag_cases x with h|h|h
  · omega
  · exact .inl h
  exact .inr h

theorem residual {z : CenteredComponents s unequalCounts} (hz : z∈singles s \ subset s) :
    ∃x : Fields s, sizes x.val 0=(2,1) ∧ leadingTag x=2 ∧ ¬touches x ∧ ConnectedComponents.mk x=z := by
  obtain ⟨⟨x,hx,rfl⟩,he⟩ := hz
  exact ⟨x,hx,(degree x).resolve_left (fun h => he (zero_degree h)),fun h => he ⟨x,h,rfl⟩,rfl⟩

theorem lower : 18≤2*(Cardinal.mk (singles 1)+Cardinal.mk (singles (-1))) := by
  rw [←eighteen]
  gcongr <;> exact Cardinal.mk_le_mk_of_subset (lifts _)
end Chambers.Dual.Tied
