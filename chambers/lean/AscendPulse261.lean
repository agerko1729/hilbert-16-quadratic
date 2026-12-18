import AscendGain261

/-! Recover three returns from the two fixed negative signs and
an intermediate positive displacement. -/
open Set
noncomputable section
namespace Chambers.Ascend
open FourCycles One.Stable Confinement
variable {p : Params} {m : Plane} {x L R : ℝ}

theorem pulse (he : p.field.eval m=0) (hy : 0<m.2) (ht : 0<p.field.trace m)
    (hx : x∈Ioo L R) (hr : ∀ r∈Icc L R, HasRay p.field m r)
    (h₁ : delta p.field m L<0) (h₂ : 0<delta p.field m x) (h₃ : delta p.field m R<0) :
    Nonempty (Stack p m) := by
  let D := delta p.field m
  have ha (r : ℝ) (hx : r∈Icc L R) : AnalyticAt ℝ D r := ((hr _ hx).regular he).1.sub analyticAt_id
  obtain ⟨u,hu,hu',_⟩ := find_cross true (f:=D) hx.1
    (fun r h => ha r ⟨h.1,h.2.trans hx.2.le⟩) ⟨h₁.le,h₂.le⟩
  obtain ⟨v,hv,hv',_⟩ := find_cross false (f:=D) hx.2
    (fun r h => ha r ⟨hx.1.le.trans h.1,h.2⟩) ⟨h₂.le,h₃.le⟩
  have hl : L<u := lt_of_le_of_ne hu.1 (fun hh => h₁.ne (hh.symm ▸ hu'))
  have hu₀ : u<x := lt_of_le_of_ne hu.2 (fun hh => h₂.ne' (hh ▸ hu'))
  have H : Cross p m u := ⟨he,hy,hr _ ⟨hu.1,hu.2.trans hx.2.le⟩,sub_eq_zero.mp hu'⟩
  have K : Cross p m v := ⟨he,hy,hr _ ⟨hx.1.le.trans hv.1,hv.2⟩,sub_eq_zero.mp hv'⟩
  obtain ⟨l,r,h₀,hL,hr',hh,_,hf⟩ := window H ht (hr L ⟨le_rfl,(hx.1.trans hx.2).le⟩).pos hu.1
  have hs (s : ℝ) (hs : s∈Icc l L) := hf s ⟨h₀.trans_le hs.1,hs.2.trans (hu.1.trans hr'.le)⟩
  obtain ⟨y,hy',hz,_⟩ := find_cross false (f:=D) hL
    (fun _ hx => ((hs _ hx).regular he).1.sub analyticAt_id) ⟨hh.le,h₁.le⟩
  exact ⟨⟨y,u,v,hy'.2.trans_lt hl,hu₀.trans_le hv.1,⟨he,hy,hs y hy',sub_eq_zero.mp hz⟩,H,K,ht.ne'⟩⟩

end Chambers.Ascend
