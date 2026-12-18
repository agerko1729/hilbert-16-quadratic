/- From the ancillary file ChamberShrinkingEnd.lean of the pinned 9c777af1 release. -/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.PathConnected

/-! A normalized strip over a topological parameter space.
The signs are sets, with no assumption of a continuous sign function. -/
open Set Filter
open scoped Topology
namespace ChamberShrinkingEnd

variable {B : Type*} [TopologicalSpace B]

def withEnd (B : Type*) : Set (B × ℝ) := Prod.snd ⁻¹' Ico 0 1
def strip (B : Type*) : Set (B × ℝ) := Prod.snd ⁻¹' Ioo 0 1
def side (W : Set (B × ℝ)) := strip B ∩ W
def lower (W : Set (B × ℝ)) := (fun b => (b, (0:ℝ))) ⁻¹' W
def fiber {Y : Type*} (W : Set (B × Y)) (b : B) := (fun t => (b,t)) ⁻¹' W
def above {Y : Type*} (W : Set (B × Y)) (S : Set B) := W ∩ Prod.fst ⁻¹' S

/-- Openness relative to the strip with its lower end attached. -/
def RelOpen (W : Set (B × ℝ)) : Prop :=
  IsOpen ((Subtype.val : withEnd B → B × ℝ) ⁻¹' W)

variable {P N W : Set (B × ℝ)} {b : B}

private theorem RelOpen.ambient (h : RelOpen W) :
    ∃ O : Set (B × ℝ), IsOpen O ∧ ∀ x ∈ withEnd B, x ∈ W ↔ x ∈ O := by
  obtain ⟨O,hO,he⟩ := isOpen_induced_iff.mp h
  exact ⟨O,hO,fun x hx => Set.ext_iff.mp he.symm ⟨x,hx⟩⟩

theorem RelOpen.open_side (h : RelOpen W) : IsOpen (side W) := by
  obtain ⟨O,ho,he⟩ := h.ambient
  have e : side W = strip B ∩ O := by
    ext x
    exact and_congr_right fun hx => he x ⟨hx.1.le,hx.2⟩
  rw [e]
  exact (isOpen_Ioo.preimage continuous_snd).inter ho

theorem RelOpen.open_lower (h : RelOpen W) : IsOpen (lower W) := by
  obtain ⟨O,ho,he⟩ := h.ambient
  have e : lower W = lower O := Set.ext fun b => he (b,0) ⟨le_rfl,zero_lt_one⟩
  rw [e]
  exact ho.preimage (continuous_id.prodMk continuous_const)

theorem RelOpen.near_lower (h : RelOpen W) (hb : b ∈ lower W) {s : ℝ} (hs : 0 < s) :
    ∃ t ∈ Ioo 0 s, (b,t) ∈ side W := by
  obtain ⟨O,ho,he⟩ := h.ambient
  have h₀ : (0:ℝ) ∈ fiber O b := (he (b,0) ⟨le_rfl,zero_lt_one⟩).mp hb
  have hc : IsOpen (fiber O b) := ho.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨l,r,hr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.mem_nhds h₀)
  obtain ⟨t,ht,hu⟩ := exists_between (lt_min hs (lt_min zero_lt_one hr.2))
  obtain ⟨h₁,h₂,h₃⟩ := (show t<s ∧ t<1 ∧ t<r by simpa only [lt_min_iff] using hu)
  exact ⟨t,⟨ht,h₁⟩,⟨ht,h₂⟩,(he (b,t) ⟨ht.le,h₂⟩).mpr (hsub ⟨hr.1.trans ht,h₃⟩)⟩

/-- Points in neither strict side represent zeros. The crossing
condition concerns interior zeros only. -/
structure Crossing (P N : Set (B × ℝ)) : Prop where
  pos : RelOpen P
  neg : RelOpen N
  exclusive : ∀ x ∈ withEnd B, x ∈ P → x ∉ N
  crosses : ∀ (b : B) (t : ℝ), t ∈ Ioo 0 1 → (b,t) ∉ P → (b,t) ∉ N →
    ∃ l r : ℝ, l < t ∧ t < r ∧ (∀ u ∈ Ioo l t, (b,u) ∈ N) ∧ (∀ u ∈ Ioo t r, (b,u) ∈ P)

namespace Crossing

variable (h : Crossing P N)
include h

private theorem before {a t : ℝ} (hat : a<t) (ht : t ∈ Ioo 0 1) (hn : (b,t) ∉ P) :
    ∃ u ∈ Ioo a t, (b,u) ∈ N := by
  have e : ∃ l<t, ∀ u ∈ Ioo l t, (b,u) ∈ N := by
    by_cases hh : (b,t) ∈ N
    · have ho : IsOpen (fiber (side N) b) := h.neg.open_side.preimage (continuous_const.prodMk continuous_id)
      obtain ⟨l,r,ht',hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds ⟨ht,hh⟩)
      exact ⟨l,ht'.1,fun _ hu => (hs ⟨hu.1,hu.2.trans ht'.2⟩).2⟩
    obtain ⟨l,_,hlt,_,hl,_⟩ := h.crosses b t ht hn hh
    exact ⟨l,hlt,hl⟩
  obtain ⟨l,hl,hh⟩ := e
  obtain ⟨u,hu,hut⟩ := exists_between (max_lt hat hl)
  exact ⟨u,⟨(le_max_left _ _).trans_lt hu,hut⟩,hh u ⟨(le_max_right _ _).trans_lt hu,hut⟩⟩

/-- A first failure of strict positivity would have strict negatives
arbitrarily close to its left, contradicting minimality. -/
theorem positive_up {a t : ℝ} (ha : (b,a) ∈ side P) (hat : a ≤ t) (ht : t < 1) :
    (b,t) ∈ side P := by
  by_contra hn
  have ho : IsOpen (fiber (side P) b) := h.pos.open_side.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨s,⟨hs,hsp⟩,hmin⟩ := (isCompact_Icc.inter_right ho.isClosed_compl).exists_isMinOn
    ⟨t,⟨hat,le_rfl⟩,hn⟩ continuousOn_id
  have h₀ : a < s := hs.1.lt_of_ne (fun e => hsp (e ▸ ha))
  have h₁ : s ∈ Ioo 0 1 := ⟨ha.1.1.trans h₀,hs.2.trans_lt ht⟩
  obtain ⟨u,hu,hun⟩ := h.before h₀ h₁ (fun hp => hsp ⟨h₁,hp⟩)
  have hp : (b,u) ∈ side P := by
    by_contra he
    exact hu.2.not_ge (hmin ⟨⟨hu.1.le,hu.2.le.trans hs.2⟩,he⟩)
  exact h.exclusive _ ⟨hp.1.1.le,hp.1.2⟩ hp.2 hun

theorem negative_down {a t : ℝ} (ht : (b,t) ∈ side N) (hat : a ≤ t) (ha : 0 < a) :
    (b,a) ∈ side N := by
  rcases hat.eq_or_lt with rfl|hat
  · exact ht
  have h₀ : a ∈ Ioo 0 1 := ⟨ha,hat.trans ht.1.2⟩
  have hn {u : ℝ} (hu : u ≤ t) (hp : (b,u) ∈ side P) : False :=
    h.exclusive _ ⟨ht.1.1.le,ht.1.2⟩ (h.positive_up hp hu ht.1.2).2 ht.2
  refine ⟨h₀,?_⟩
  by_contra hneg
  obtain ⟨_,r,_,hr,_,hpos⟩ := h.crosses b a h₀ (fun hp => hn hat.le ⟨h₀,hp⟩) hneg
  obtain ⟨u,hu,hut⟩ := exists_between (lt_min hat hr)
  have hu' := hut.trans_le (min_le_left _ _)
  exact hn hu'.le ⟨⟨ha.trans hu,hu'.trans ht.1.2⟩,hpos u ⟨hu,hut.trans_le (min_le_right _ _)⟩⟩

theorem positive_interval (b : B) : (fiber (side P) b).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => h.positive_up hx hz.1 (hz.2.trans_lt hy.1.2)⟩

theorem negative_interval (b : B) : (fiber (side N) b).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => h.negative_down hy hz.2 (hx.1.1.trans_le hz.1)⟩

end Crossing

/-- An open set with preconnected fibers is connected over every
connected subset of its projection, even if this subset is not open. -/
theorem connected_above {Y : Type*} [TopologicalSpace Y] {W : Set (B × Y)}
    (ho : IsOpen W) (hf : ∀ b, IsPreconnected (fiber W b))
    {S : Set B} (hc : IsConnected S) (hs : S ⊆ Prod.fst '' W) :
    IsConnected (above W S) := by
  constructor
  · obtain ⟨b,hb⟩ := hc.1
    obtain ⟨x,hx,he⟩ := hs hb
    exact ⟨x,hx,show x.1∈ S by rw [he]; exact hb⟩
  rintro U V hU hV hUV ⟨x,hx,hxU⟩ ⟨y,hy,hyV⟩
  have hsub : S ⊆ Prod.fst '' (W ∩ U) ∪ Prod.fst '' (W ∩ V) := by
    intro b hb
    obtain ⟨z,hz,rfl⟩ := hs hb
    rcases hUV ⟨hz,hb⟩ with hu|hv
    · exact .inl ⟨z,⟨hz,hu⟩,rfl⟩
    exact .inr ⟨z,⟨hz,hv⟩,rfl⟩
  obtain ⟨b,hb,⟨⟨a,t⟩,ha,he⟩,⟨⟨c,r⟩,hr,he'⟩⟩ :=
    hc.2 _ _ (isOpenMap_fst _ (ho.inter hU)) (isOpenMap_fst _ (ho.inter hV)) hsub
      ⟨x.1,hx.2,x,⟨hx.1,hxU⟩,rfl⟩ ⟨y.1,hy.2,y,⟨hy.1,hyV⟩,rfl⟩
  change a=b at he
  change c=b at he'
  subst a
  subst c
  have ht : Continuous (fun t : Y => (b,t)) := continuous_const.prodMk continuous_id
  obtain ⟨u,hu,hu₁,hu₂⟩ := hf b _ _ (hU.preimage ht) (hV.preimage ht)
    (fun z hz => hUV ⟨hz,hb⟩) ⟨t,ha⟩ ⟨r,hr⟩
  exact ⟨(b,u),⟨hu,hb⟩,hu₁,hu₂⟩

/-- It is positive *lower endpoints in the same base* which must
accumulate on every zero lower endpoint. -/
def Approachable (P N : Set (B × ℝ)) : Prop :=
  ∀ b, b ∉ lower P → b ∉ lower N → b ∈ closure (lower P)

namespace Crossing
variable (h : Crossing P N)
include h

theorem positive_from_end (he : b ∈ lower P) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    (b,s) ∈ side P := by
  obtain ⟨t,ht,hp⟩ := h.pos.near_lower he hs.1
  exact h.positive_up hp ht.2.le hs.2

theorem negative_misses (hn : b ∈ Prod.fst '' side N) : b ∉ closure (lower P) := by
  intro he
  have ho := isOpenMap_fst _ h.neg.open_side
  obtain ⟨_,⟨⟨x,t⟩,ht,rfl⟩,hx⟩ := mem_closure_iff.mp he _ ho hn
  have hp := h.positive_from_end hx ht.1
  exact h.exclusive _ ⟨ht.1.1.le,ht.1.2⟩ hp.2 ht.2

/-- The negative projection can be identified without assuming a
positive point on every open fiber or connectedness of the base. -/
theorem negative_projection (ha : Approachable P N) :
    Prod.fst '' side N = lower N := by
  ext b
  constructor
  · intro hn
    by_contra hh
    have hm := h.negative_misses hn
    exact hm (ha b (fun hp => hm (subset_closure hp)) hh)
  intro hn
  obtain ⟨t,_,ht⟩ := h.neg.near_lower hn zero_lt_one
  exact ⟨(b,t),ht,rfl⟩

theorem down_to_end (ha : Approachable P N) {t : ℝ} (hn : (b,t) ∈ side N)
    {u : ℝ} (hu : u ∈ Icc 0 t) : (b,u) ∈ N := by
  rcases hu.1.eq_or_lt with rfl|hz
  · have hb : b ∈ Prod.fst '' side N := ⟨(b,t),hn,rfl⟩
    rw [h.negative_projection ha] at hb
    exact hb
  exact (h.negative_down hn hu.2 hz).2

theorem positive_connected [ConnectedSpace B] (hp : ∀ b, ∃ t, (b,t) ∈ side P) :
    IsConnected (side P) := by
  have hs : (univ : Set B) ⊆ Prod.fst '' side P := by
    intro b _
    obtain ⟨t,ht⟩ := hp b
    exact ⟨(b,t),ht,rfl⟩
  have hc := connected_above h.pos.open_side (fun b => (h.positive_interval b).isPreconnected)
    isConnected_univ hs
  simpa only [above,preimage_univ,inter_univ] using hc

theorem negative_connected (ha : Approachable P N) {S : Set B} (hc : IsConnected S)
    (hs : S ⊆ lower N) : IsConnected (above (side N) S) := by
  rw [←h.negative_projection ha] at hs
  exact connected_above h.neg.open_side (fun b => (h.negative_interval b).isPreconnected) hc hs

theorem negative_component (ha : Approachable P N) (hb : b ∈ lower N) :
    IsConnected (above (side N) (connectedComponentIn (lower N) b)) :=
  h.negative_connected ha (isConnected_connectedComponentIn_iff.mpr hb) (connectedComponentIn_subset _ _)

/-- The components of the negative side are precisely the lifts of
the components of its strict lower endpoints. -/
theorem negative_component_eq (ha : Approachable P N) {x : B × ℝ} (hx : x ∈ side N) :
    connectedComponentIn (side N) x = above (side N) (connectedComponentIn (lower N) x.1) := by
  have hb : x.1 ∈ lower N := (h.negative_projection ha) ▸ mem_image_of_mem _ hx
  apply Subset.antisymm
  · have ht : Prod.fst '' connectedComponentIn (side N) x ⊆ lower N := by
      rw [←h.negative_projection ha]
      exact image_mono (connectedComponentIn_subset _ _)
    have hp : IsPreconnected (Prod.fst '' connectedComponentIn (side N) x) :=
      isPreconnected_connectedComponentIn.image _ continuous_fst.continuousOn
    have hc := hp.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hx)) ht
    exact fun z hz => ⟨connectedComponentIn_subset _ _ hz,hc (mem_image_of_mem _ hz)⟩
  exact (h.negative_component ha hb).2.subset_connectedComponentIn
    ⟨hx,mem_connectedComponentIn hb⟩ inter_subset_left

end Crossing

private abbrev Level := Ioo (0:ℝ) 1
private def atLevel (W : Set (B × ℝ)) (t : Level) := {b | (b,(t:ℝ)) ∈ W}

private theorem common_level (h : RelOpen W)
    (hd : Directed (· ⊆ ·) (atLevel (side W))) {S : Set B}
    (hk : IsCompact S) (hs : S ⊆ Prod.fst '' side W) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∀ b ∈ S, (b,t) ∈ side W := by
  have : Nonempty Level := ⟨⟨1/2,by norm_num⟩⟩
  have ho (t : Level) : IsOpen (atLevel (side W) t) :=
    h.open_side.preimage (continuous_id.prodMk continuous_const)
  have hc : S ⊆ ⋃ t, atLevel (side W) t := by
    intro b hb
    obtain ⟨⟨c,t⟩,ht,rfl⟩ := hs hb
    exact mem_iUnion_of_mem ⟨t,ht.1⟩ ht
  obtain ⟨t,ht⟩ := hk.elim_directed_cover _ ho hc hd
  exact ⟨t,t.property,ht⟩

theorem Crossing.high (h : Crossing P N) {S : Set B} (hk : IsCompact S)
    (hs : S ⊆ Prod.fst '' side P) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∀ b ∈ S, ∀ u ∈ Ico t 1, (b,u) ∈ side P := by
  have hi : Monotone (atLevel (side P)) := fun _ t hst _ hb => h.positive_up hb hst t.property.2
  obtain ⟨t,ht,hp⟩ := common_level h.pos hi.directed_le hk hs
  exact ⟨t,ht,fun b hb u hu => h.positive_up (hp b hb) hu.1 hu.2⟩

theorem Crossing.low (h : Crossing P N) {S : Set B} (hk : IsCompact S)
    (hs : S ⊆ Prod.fst '' side N) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∀ b ∈ S, ∀ u ∈ Ioc 0 t, (b,u) ∈ side N := by
  have hi : Antitone (atLevel (side N)) := fun s _ hst _ hb => h.negative_down hb hst s.property.1
  obtain ⟨t,ht,hp⟩ := common_level h.neg hi.directed_le hk hs
  exact ⟨t,ht,fun b hb u hu => h.negative_down (hp b hb) hu.2 hu.1⟩

/-- Move vertically at each end and follow the base path at one
common level in between. The lifted path stays over the given subset. -/
private theorem joined_iff {S : Set B}
    (hf : ∀ b, (fiber W b).OrdConnected)
    (hc : ∀ K : Set B, IsCompact K → K ⊆ S → ∃ t : ℝ, ∀ b ∈ K, (b,t) ∈ W)
    {x y : B × ℝ} (hx : x ∈ above W S) (hy : y ∈ above W S) :
    JoinedIn (above W S) x y ↔ JoinedIn S x.1 y.1 := by
  constructor
  · intro h
    exact (h.map continuous_fst.continuousOn).mono (by rintro _ ⟨z,hz,rfl⟩; exact hz.2)
  rintro ⟨γ,hγ⟩
  obtain ⟨t,ht⟩ := hc (range γ) (isCompact_range γ.continuous) (by rintro _ ⟨u,rfl⟩; exact hγ u)
  have lift : JoinedIn (above W S) (x.1,t) (y.1,t) :=
    ⟨γ.map (continuous_id.prodMk continuous_const),fun u => ⟨ht _ (mem_range_self u),hγ u⟩⟩
  have vertical (z : B × ℝ) (hz : z ∈ above W S) (hz' : (z.1,t) ∈ W) :
      JoinedIn (above W S) z (z.1,t) := by
    have hpath := ((hf z.1).convex.isPathConnected ⟨z.2,hz.1⟩).joinedIn z.2 hz.1 t hz'
    have he : Continuous (fun u : ℝ => (z.1,u)) := continuous_const.prodMk continuous_id
    exact (hpath.map he.continuousOn).mono (by rintro _ ⟨u,hu,rfl⟩; exact ⟨hu,hz.2⟩)
  exact (vertical _ hx lift.source_mem.1).trans (lift.trans (vertical _ hy lift.target_mem.1).symm)

theorem Crossing.positive_joined (h : Crossing P N) {S : Set B} (hs : S ⊆ Prod.fst '' side P)
    {x y : B × ℝ} (hx : x ∈ above (side P) S) (hy : y ∈ above (side P) S) :
    JoinedIn (above (side P) S) x y ↔ JoinedIn S x.1 y.1 := by
  refine joined_iff h.positive_interval ?_ hx hy
  intro K hk hk'
  obtain ⟨t,ht,hu⟩ := h.high hk (hk'.trans hs)
  exact ⟨t,fun b hb => hu b hb t ⟨le_rfl,ht.2⟩⟩

theorem Crossing.negative_joined (h : Crossing P N) (ha : Approachable P N)
    {S : Set B} (hs : S ⊆ lower N)
    {x y : B × ℝ} (hx : x ∈ above (side N) S) (hy : y ∈ above (side N) S) :
    JoinedIn (above (side N) S) x y ↔ JoinedIn S x.1 y.1 := by
  rw [←h.negative_projection ha] at hs
  refine joined_iff h.negative_interval ?_ hx hy
  intro K hk hk'
  obtain ⟨t,ht,hu⟩ := h.low hk (hk'.trans hs)
  exact ⟨t,fun b hb => hu b hb t ⟨ht.1,le_rfl⟩⟩

end ChamberShrinkingEnd
