import VacantRow261
import ChartQuartic261

/-! Count vacant coefficient components by reaching finitely many
actual fields and realizing distinct locally constant labels. -/
open Function Set
noncomputable section
namespace Chambers
open Wheel
variable {r : Profile} {n : ℕ}

def VacantCover (r : Profile) (n : ℕ) :=
  ∃ base : Fin n → Coeff, ∀ f : U, NoOrbit f → profile f = r → ∃ i, JoinedIn U f.val (base i)

theorem VacantCover.upper (h : VacantCover r n) : (vacantRow r).encard ≤ n := by
  classical
  obtain ⟨base,hb⟩ := h
  rcases eq_empty_or_nonempty (vacantRow r) with he|⟨a,_⟩
  · simp [he]
  let H : Fin n → ConnectedComponents U := fun i =>
    if h : base i ∈ U then ConnectedComponents.mk (⟨base i,h⟩ : U) else a
  have hc : vacantRow r ⊆ H '' univ := by
    rintro _ ⟨f,hf,hr,rfl⟩
    obtain ⟨i,hi⟩ := hb f hf hr
    refine ⟨i,mem_univ _,?_⟩
    simp only [H,hi.target_mem,dite_true]
    exact (mk_eq_of_joined hi.joined_subtype).symm
  simpa using (encard_le_encard hc).trans (encard_image_le _ _)

theorem color_lower (h : ∀ i : Fin n, Chart.Realized r i.val) : n ≤ (vacantRow r).encard := by
  choose f hf hr hc using h
  let H (i : Fin n) := ConnectedComponents.mk (⟨f i,(hf i).1⟩ : U)
  have he : Injective H := by
    intro i j h
    exact Fin.ext ((hc i).symm.trans ((Chart.ink_eq h).trans (hc j)))
  have hs : range H ⊆ vacantRow r := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨f i,(hf i).1⟩,(noOrbit_iff_empty (hf i).1).mpr (hf i),hr i,rfl⟩
  simpa [he.encard_range] using encard_le_encard hs

theorem VacantCover.count (h : VacantCover r n) (hl : ∀ i : Fin n, Chart.Realized r i.val) :
    (vacantRow r).encard = n := le_antisymm h.upper (color_lower hl)

theorem joined_reverse {f g : Coeff} (h : JoinedIn U f g) : JoinedIn U (-f) (-g) :=
  (h.map continuous_neg.continuousOn).mono (by rintro _ ⟨x,hx,rfl⟩; exact (neg_U _).mpr hx)

theorem VacantCover.reverse (h : VacantCover r n) : VacantCover (Node.swapSign r) n := by
  obtain ⟨base,hb⟩ := h
  refine ⟨fun i => -base i,?_⟩
  intro f ho he
  have he' : profile (-f.val) = r := by rw [Node.neg_profile,he]; rfl
  obtain ⟨i,hj⟩ := hb ⟨-f.val,(neg_U _).mpr f.property⟩ ho.neg he'
  exact ⟨i,by simpa only [neg_neg] using joined_reverse hj⟩

end Chambers
