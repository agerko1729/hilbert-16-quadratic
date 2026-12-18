import EmptyFirst261
import SingleBoth261
import TwinCount261
import TwinEnd261
import TrioCount261
import TripleCount261
import TrineCount261

/-! Exact chamber count for all fields without periodic orbits. -/
open Set
noncomputable section
namespace Chambers

def vacantComponents : Set (ConnectedComponents U) :=
  {c | ∃ f : U, Wheel.NoOrbit f ∧ ConnectedComponents.mk f=c}

namespace Vacant

def extra : List Profile :=
  [(1,2,2,0),(1,2,0,2),(3,2,2,0),(3,2,0,2),(3,0,2,0),(3,0,0,2),
   (1,1,2,1),(1,1,1,2),(3,1,2,1),(3,1,1,2),(3,1,3,0),(3,1,0,3)]

theorem outside (r : Profile) (h : r ∈ extra) : 1 < r.2.2.1 ∨ 1 < r.2.2.2 := by
  simp only [extra,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem table (a b p q : ℕ) (ha : a=1 ∨ a=3)
    (hs : p+q=2 ∧ (b=0 ∨ b=2) ∨ p+q=3 ∧ b=1)
    (hv : a=1 → b<2 → 0<p ∧ 0<q)
    (he : ¬(p≤1 ∧ q≤1)) : (a,b,p,q) ∈ extra := by
  rcases hs with ⟨hm,hb⟩|⟨hm,rfl⟩
  · have hh : p=2 ∧ q=0 ∨ p=0 ∧ q=2 := by omega
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      first | decide | have hh := hv rfl (by decide);omega
  have hh : p=3 ∧ q=0 ∨ p=2 ∧ q=1 ∨ p=1 ∧ q=2 ∨ p=0 ∧ q=3 := by omega
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases ha with rfl|rfl <;>
    first | decide | have hh := hv rfl (by decide);omega

theorem possible {f : Coeff} (hf : f ∈ U) (ho : Wheel.NoOrbit f)
    (h : ¬((Zeros.sources f).ncard ≤ 1 ∧ (Zeros.sinks f).ncard ≤ 1)) : profile f ∈ extra := by
  obtain ⟨hn,he⟩ := Zeros.profile_index hf
  have hl := leadingTag_cases f
  refine table (angularTag f) (Zeros.saddles f).ncard _ _ (angularTag_cases f) ?_ ?_ h
  · omega
  intro ha hb
  exact Single.counts hf ho ha (by omega)

def rows (l : List Profile) : Set (ConnectedComponents U) :=
  {c | ∃ r ∈ l, c ∈ vacantRow r}

theorem partition : vacantComponents = emptyFirst ∪ rows extra := by
  ext c
  constructor
  · rintro ⟨f,hn,rfl⟩
    by_cases he : (Zeros.sources f).ncard ≤ 1 ∧ (Zeros.sinks f).ncard ≤ 1
    · exact .inl ⟨f,hn,he.1,he.2,rfl⟩
    exact .inr ⟨_,possible f.2 hn he,f,hn,rfl,rfl⟩
  rintro (⟨f,hn,_,_,rfl⟩|⟨_,_,f,hn,_,rfl⟩) <;> exact ⟨f,hn,rfl⟩

theorem separate : Disjoint emptyFirst (rows extra) := by
  apply disjoint_left.mpr
  rintro _ ⟨f,_,hp,hq,rfl⟩ ⟨r,hr,he⟩
  rw [←((vacantRow_iff r f).mp he).2] at hr
  rcases outside _ hr with h|h
  · exact h.not_ge hp
  exact h.not_ge hq

theorem sum_rows (l : List Profile) (hl : l.Nodup) :
    (rows l).encard = (l.map (fun r => (vacantRow r).encard)).sum := by
  induction l with
  | nil =>
    have he : rows []=∅ := by ext;simp [rows]
    simp [he]
  | cons r l ih =>
    have he : rows (r::l)=vacantRow r ∪ rows l := by ext;simp [rows]
    have hd : Disjoint (vacantRow r) (rows l) := by
      apply disjoint_left.mpr
      rintro _ h ⟨v,hv,h'⟩
      have hn : r ≠ v := by rintro rfl;exact (List.nodup_cons.mp hl).1 hv
      exact disjoint_left.mp (vacantRow_disjoint hn) h h'
    simp only [he,encard_union_eq hd,ih (List.nodup_cons.mp hl).2,List.map_cons,List.sum_cons]

theorem total : (rows extra).encard=24 := by
  rw [sum_rows extra (by decide)]
  simp only [extra,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Twin.small_sources,Twin.small_sinks,Twin.large_sources,Twin.large_sinks,Twin.high_sources,Twin.high_sinks,
    Trio.two_sources,Trio.two_sinks,AlignTrio.two_sources,AlignTrio.two_sinks,Trine.sources,Trine.sinks]
  norm_num

end Vacant

theorem exactly_thirty_nine_vacant : vacantComponents.encard=39 := by
  rw [Vacant.partition,encard_union_eq Vacant.separate,exactly_fifteen_empty_first,Vacant.total]
  norm_num

namespace Affine

theorem vacant_image : emptyMap_cont.connectedComponentsMap '' univ=vacantComponents := by
  ext c
  constructor
  · rintro ⟨d,_,rfl⟩
    obtain ⟨f,rfl⟩ := ConnectedComponents.surjective_coe d
    rw [Continuous.connectedComponentsMap_mk]
    exact ⟨emptyMap f,(noOrbit_iff_empty f.2.1).mpr f.2,rfl⟩
  rintro ⟨f,hn,rfl⟩
  let g : emptySubset := ⟨f.val,(noOrbit_iff_empty f.2).mp hn⟩
  exact ⟨_,mem_univ _,emptyMap_cont.connectedComponentsMap_mk g⟩

theorem countEmpty_exact : countEmpty=39 := by
  have he := exactly_thirty_nine_vacant
  rw [←vacant_image,emptyMap_injective.encard_image,encard_univ] at he
  exact Cardinal.toENat_eq_natCast.mp he

end Affine
end Chambers
