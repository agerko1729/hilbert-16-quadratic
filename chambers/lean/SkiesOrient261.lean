import SkiesSingle261
import SkiesBoth261
import TwinSection261

/-! Every normalized field with a lone occupied nest and three
finite marks reaches the extreme chart up to direct motion,
reflection and reversal. A vanishing transverse constant is
removed by a small perturbation inside U. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies
open Chambers.Affine Wheel Chart
abbrev Family := sourceFields (-1) equalCounts
variable {f g : Coeff} {w : Trine.Data} {M : Matrix2} {u : Plane}
variable {x y : Family} {i j : Bool × Bool}

theorem along {p s : ℕ} (hj : JoinedIn U f g) (ht : (marks f).ncard=p) (hl : leadingTag f=(s:ℤ)) :
    (marks g).ncard=p ∧ leadingTag g=(s:ℤ) := by
  have he := Duet.joined_profile hj
  simp only [profile,Zeros.counts,Prod.mk.injEq] at he
  have ha := (Zeros.profile_index hj.source_mem).2
  have hb := (Zeros.profile_index hj.target_mem).2
  rw [mark_count hj.source_mem] at ht
  rw [mark_count hj.target_mem]
  omega

def nudge (f : Coeff) (t : ℝ) := fun i : Fin 12=> f i+if i=6 then t else 0
theorem leave (hf : f∈U) (hc : Form f) : ∃g,Form g ∧ g 6≠0 ∧ JoinedIn U f g := by
  by_cases hn : f 6≠0
  · exact ⟨f,hc,hn,.refl hf⟩
  have ht : f 6=0 := not_not.mp hn
  have h₀ : nudge f 0=f := by ext i;simp [nudge]
  have hp : Continuous (nudge f) := by
    apply continuous_pi
    intro i
    by_cases h : i=6 <;> simp [nudge,h] <;> fun_prop
  have hv : ∀ᶠ t in 𝓝 (0:ℝ),nudge f t∈U :=
    hp.continuousAt.eventually_mem (open_U.mem_nhds (h₀.symm ▸ hf))
  obtain ⟨a,b,hab,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  obtain ⟨c,hc₀,hcb⟩ := exists_between hab.2
  refine ⟨nudge f c,by simpa [Form,Rect,Either,nudge] using hc,by simpa [nudge,ht] using hc₀.ne',?_⟩
  simpa only [h₀] using Twin.interval hp hc₀.le (fun t ht=>h ⟨hab.1.trans_le ht.1,ht.2.trans_lt hcb⟩)

theorem frame_join (ha : Pushes M u f g) (hf : f∈U) :
    JoinedIn U f g ∨ JoinedIn U f (reflect g) := by
  rcases lt_or_gt_of_ne ha.nonsingular with hd|hd
  · right
    apply (ha.comp (mirror_push g)).joined _ hf
    rw [det_comp]
    exact mul_pos_of_neg_of_neg (by norm_num [mirror2,determinant,wedge]) hd
  exact .inl (ha.joined hd hf)

theorem Ready.oriented (h : Ready f) (hf : f∈U) :
    ∃ (w : Trine.Data) (b : Bool),w.Roots ∧ JoinedIn U (orient (false,b) f) w.f := by
  obtain ⟨w,M,u,hw,hm⟩ := h
  rcases frame_join hm (hm.regular.mp hf) with he|he
  · exact ⟨w,false,hw,he.symm⟩
  exact ⟨w,true,hw,he.symm⟩

theorem Pop.regular (h : Pop f) (hf : f∈U) :
    ∃ (w : Trine.Data) (i : Bool×Bool),w.Roots ∧ JoinedIn U (orient i f) w.f := by
  have he : leadingTag f≠ -2 := by rw [h.2.1];norm_num
  obtain ⟨_,_,_,_,hj⟩ := Chart.normalize hf h.1 he
  obtain ⟨g,hg,ha,hv⟩ := leave hj.target_mem (form hf h.1 he)
  have hp := hj.trans hv
  obtain ⟨hm,hh⟩ := along (s:=2) hp (h.marks hf) h.2.1
  have hk : 1<g 3 := by rcases hg.tags with h|h;omega;exact h.1
  rcases ready_rect hg ha hk hm with h'|h'
  · obtain ⟨w,b,hw,hu⟩ := h'.oriented hp.target_mem
    exact ⟨w,(false,b),hw,(orient_joined (false,b) hp).trans hu⟩
  obtain ⟨w,b,hw,hu⟩ := h'.oriented ((neg_U _).mpr hp.target_mem)
  exact ⟨w,(true,b),hw,(orient_joined (true,b) hp).trans hu⟩

theorem same (h : JoinedIn U (orient i x.val) (orient j y.val)) :
    ConnectedComponents.mk x = ConnectedComponents.mk y := by
  have he : ConnectedComponents.mk (display i x) =
      ConnectedComponents.mk (display j y) := mk_eq_of_joined h.joined_subtype
  rw [←(display_cont _).connectedComponentsMap_mk x,←(display_cont _).connectedComponentsMap_mk y] at he
  have hh := Capture.upper.expand_bijective.1 (a₁:=.inr (.inl (i,.inr (ConnectedComponents.mk x))))
    (a₂:=.inr (.inl (j,.inr (ConnectedComponents.mk y)))) he
  exact Sum.inr.inj (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj hh)))

theorem marked (hj : JoinedIn U (orient i x.val) f) :
    ∃m,Suitable i f m ∧ equalCounts (sizes f m) := by
  let y : U := ⟨f,hj.target_mem⟩
  let e : Expansion := .inr (.inl (i,.inr (ConnectedComponents.mk x)))
  have hr : Represents (display i x) e := identifies_display i x
  have he := Represents.unique (decode_spec (display i x)) hr
  have h : ConnectedComponents.mk y=ConnectedComponents.mk (display i x) :=
    mk_eq_of_joined hj.symm.joined_subtype
  have hh := Capture.upper.decode_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.1 h) mem_connectedComponent
  have hw := decode_spec y
  rw [hh,he] at hw
  exact Names.mark hw

end Chambers.Skies