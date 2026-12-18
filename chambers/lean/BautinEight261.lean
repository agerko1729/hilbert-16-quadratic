import BautinPieces261

/-! The regular splitting chambers that accumulate at a
cleared third-order weak focus. No access assertion about
fields remote from this locus is used in the bound. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin
variable {z : Mark} {c : ConnectedComponents U}

def drop (x : Lane) : U := ⟨x.val.1,x.property.2.1⟩
theorem drop_cont : Continuous drop := continuous_subtype_val.fst.subtype_mk _

def Attached (c : ConnectedComponents U) (z : Mark) :=
  z∈closure {w | ∃ h : w∈Lane,ConnectedComponents.mk (drop ⟨w,h⟩)=c}
def attached := {c | ∃ z∈Cleared, Attached c z}

theorem cap_selects (i : Piece) : ∃ c, ∀ z∈cap i, Selects Lane Lane z c := by
  have hg (q) (hq : q∈cap i) := local_lane (cap_inside i hq)
  obtain ⟨x,hx⟩ := (cap_path i).isConnected.1
  obtain ⟨c,hc⟩ := (hg x hx).selects Subset.rfl
  refine ⟨c,fun y hy => ?_⟩
  obtain ⟨d,hd⟩ := (hg y hy).selects Subset.rfl
  rw [wall_selection (cap_path i).isConnected.isPreconnected Subset.rfl hg hx hy hc hd]
  exact hd

def chosen (i : Piece) := drop_cont.connectedComponentsMap (cap_selects i).choose

theorem chosen_near (i : Piece) (hz : z∈cap i) :
    ∀ᶠ w in 𝓝 z, ∀ h : w∈Lane, ConnectedComponents.mk (drop ⟨w,h⟩)=chosen i := by
  filter_upwards [(cap_selects i).choose_spec z hz] with w hw h
  rw [←drop_cont.connectedComponentsMap_mk,hw h h];rfl

theorem chosen_iff (i : Piece) (hz : z∈cap i) : Attached c z ↔ c=chosen i := by
  have he := chosen_near i hz
  constructor
  · intro h
    obtain ⟨w,hw,hL,hc⟩ := mem_closure_iff_nhds.mp h _ he
    exact hc.symm.trans (hw hL)
  rintro rfl
  apply mem_closure_iff_nhds.mpr
  intro V hV
  have hc := (local_lane (cap_inside i hz)).1
  obtain ⟨w,⟨hw,h₁⟩,h₂⟩ := mem_closure_iff_nhds.mp hc _ (inter_mem hV he)
  exact ⟨w,hw,h₂,h₁ h₂⟩

theorem attached_eq : attached=range chosen := by
  ext c
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨i,hi⟩ := covered hz
    exact ⟨i,((chosen_iff i hi).mp he).symm⟩
  rintro ⟨i,rfl⟩
  obtain ⟨z,hz⟩ := (cap_path i).isConnected.1
  exact ⟨z,cap_inside i hz,(chosen_iff i hz).mpr rfl⟩

theorem at_most_eight : Cardinal.mk attached ≤ 8 := by
  rw [attached_eq]
  calc
    Cardinal.mk (range chosen) ≤ Cardinal.mk Piece := Cardinal.mk_range_le
    _ = 8 := by rw [Cardinal.mk_fintype,card_piece];norm_num

theorem cleared_upper : Cardinal.mk (ConnectedComponents Cleared) ≤ 8 := by
  let x := fun i => (cap_path i).isConnected.1.choose
  have hx (i) : x i∈cap i := (cap_path i).isConnected.1.choose_spec
  let X := fun i => (⟨x i,cap_inside i (hx i)⟩ : Cleared)
  have hh : Surjective (ConnectedComponents.mk ∘ X) := by
    intro c
    obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i,hi⟩ := covered z.property
    exact ⟨i,mk_eq_of_joined (((cap_path i).joinedIn _ (hx i) _ hi).mono (cap_inside i)).joined_subtype⟩
  calc
    _ ≤ Cardinal.mk Piece := Cardinal.mk_le_of_surjective hh
    _ = 8 := by rw [Cardinal.mk_fintype,card_piece];norm_num

theorem attached_of_reach {x : U} (hz : z∈Cleared)
    (ha : z∈closure {w | w∈Lane ∧ JoinedIn U x w.1}) : ConnectedComponents.mk x∈attached := by
  refine ⟨z,hz,closure_mono ?_ ha⟩
  rintro w ⟨h,he⟩
  exact ⟨h,mk_eq_of_joined he.symm.joined_subtype⟩
end Chambers.Bautin
