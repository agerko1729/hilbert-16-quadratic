import MarkedUpper261
import Retain261

/-! Decoding an occupied field in the expansion. A one-nest field
fixes both orientation choices. In a two-nest field the clockwise
choice of mark fixes the single remaining bit. -/
open Function Set
noncomputable section
namespace Chambers.Affine

variable {s : ℝ} {Q : ℕ∞ × ℕ∞ → Prop} {f : Coeff} {p q : Plane}
variable {b d : Bool × Bool}

theorem unique_of_equal (he : equalCounts (sizes f p)) (hq : occupied f q) : q = p := by
  have sub : (field f).nest p ⊆ (field f).cycles := fun _ h => h.1
  have eqn := (cycles_finite f).eq_of_subset_of_encard_le' sub he.le
  obtain ⟨G,hG⟩ := hq
  by_contra hn
  exact Set.disjoint_left.mp ((FourCycles.disk_marks _).disjoint hn) hG
    (eqn.symm ▸ hG.1)

theorem CW.axis (h : CW f p) : 0 < (jac f p).2.1 := by
  simpa [act,wedge] using h (0,1) (by simp)

def orientPt (b : Bool × Bool) (p : Plane) := if b.2 then flipY p else p

theorem orientPt_twice (b : Bool × Bool) (p : Plane) : orientPt b (orientPt b p) = p := by
  unfold orientPt
  split_ifs <;> simp [flipY_twice]

theorem orientPt_zero (b : Bool × Bool) : orientPt b 0 = 0 := by
  simp [orientPt,flipY_zero]

theorem orientPt_cont (b : Bool × Bool) : Continuous (orientPt b) := by
  unfold orientPt
  by_cases hb : b.2 <;> simp [hb,flipY] <;> constructor <;> fun_prop

theorem sizes_orient (b : Bool × Bool) (f : Coeff) (p : Plane) :
    sizes (orient b f) (orientPt b p) = sizes f p := by
  rcases b with ⟨(_|_),(_|_)⟩
  · rfl
  · exact (sizes_reflect f p).symm
  · exact (sizes_neg f p).symm
  · exact ((sizes_neg f p).trans (sizes_reflect (-f) p)).symm

theorem tr_orient (b : Bool × Bool) (f : Coeff) (p : Plane) :
    tr (orient b f) (orientPt b p) = if b.1 then -tr f p else tr f p := by
  rcases b with ⟨(_|_),(_|_)⟩ <;> simp [orient,orientPt,reflect_tr,negate_trace]

theorem axis_orient (b : Bool × Bool) (f : Coeff) (p : Plane) :
    (jac (orient b f) (orientPt b p)).2.1 =
      if b.1 = b.2 then (jac f p).2.1 else -(jac f p).2.1 := by
  have hn : (jac (-f) p).2.1 = -(jac f p).2.1 := by simp [jac]; ring
  rcases b with ⟨(_|_),(_|_)⟩ <;> simp [orient,orientPt,flip_axis,hn]

theorem center_id (h : Centered f) : center f 0 = f := by
  simp [center,h.2,change_id]

structure Suitable (b : Bool × Bool) (f : Coeff) (p : Plane) : Prop where
  occ : occupied f p
  time : 0 < tr (orient b f) (orientPt b p)
  axis : 0 < (jac (orient b f) (orientPt b p)).2.1

theorem Suitable.oriented (h : Suitable b f p) : occupied (orient b f) (orientPt b p) := by
  rw [occupied_iff,sizes_orient]
  exact occupied_iff.1 h.occ

theorem Suitable.cw (h : Suitable b f p) : CW (orient b f) (orientPt b p) :=
  CW.of_focus (occupied_focus h.oriented).2 h.axis

theorem Suitable.same_mark (h : Suitable b f p) (h' : Suitable b f q) : p = q := by
  rw [←orientPt_twice b p,←orientPt_twice b q,unique_clockwise h.oriented h'.oriented h.cw h'.cw]

theorem Suitable.same_bits (h : Suitable b f p) (h' : Suitable d f p) : b = d := by
  have ht := h.time
  have ht' := h'.time
  rw [tr_orient] at ht ht'
  have ha := h.axis
  have ha' := h'.axis
  rw [axis_orient] at ha ha'
  rcases b with ⟨(_|_),(_|_)⟩ <;> rcases d with ⟨(_|_),(_|_)⟩ <;>
    simp at ht ht' ha ha' ⊢ <;> linarith only [ht,ht',ha,ha']

theorem Suitable.clockwise {a : Bool} (h : Suitable (a,a) f p) : CW f p := by
  have ha := h.axis
  rw [axis_orient,ite_eq_left rfl] at ha
  exact CW.of_focus (occupied_focus h.occ).2 ha

def value (b : Bool × Bool) (f : Coeff) (p : Plane) := center (orient b f) (orientPt b p)

theorem Suitable.value_mem (h : Suitable b f p) (hf : f ∈ U) (hs : sigma f = s)
    (hq : Q (sizes f p)) : value b f p ∈ sourceFields s Q := by
  have ht : JoinedIn U (orient b f) (value b f p) :=
    center_joined ((orient_regular b _).2 hf) h.time
  have he : sizes f p = sizes (value b f p) 0 :=
    (sizes_orient b f p).symm.trans (sizes_center h.time)
  exact ⟨ht.target_mem,(sigma_joined ht).symm.trans ((orient_sign b f).trans hs),
    center_spec (occupied_focus h.oriented).1 h.time,h.cw.center h.time,
    occupied_iff.2 (he ▸ occupied_iff.1 h.occ),he ▸ hq⟩

theorem suitable_of_oriented (hp : occupied f p)
    (ht : 0 < tr (orient b f) q) (hc : CW (orient b f) q)
    (he : sizes f p = sizes (orient b f) q) :
    ∃ r, Suitable b f r ∧ sizes f r = sizes f p := by
  have hs := sizes_orient b f (orientPt b q)
  rw [orientPt_twice,←he] at hs
  refine ⟨orientPt b q,⟨occupied_iff.2 (hs ▸ occupied_iff.1 hp),?_,?_⟩,hs.symm⟩
  · rwa [orientPt_twice]
  · rw [orientPt_twice]; exact hc.axis

def Identifies (b : Bool × Bool) (f : Coeff) (k : CenteredComponents s Q) :=
  sigma f = s ∧ ∃ p, Suitable b f p ∧ Q (sizes f p) ∧
    ∃ y : sourceFields s Q, y.val = value b f p ∧ ConnectedComponents.mk y = k

theorem Identifies.unique {k l : CenteredComponents s Q}
    (h : Identifies b f k) (h' : Identifies b f l) : k = l := by
  obtain ⟨_,p,hp,_,y,hy,rfl⟩ := h
  obtain ⟨_,q,hq,_,z,hz,rfl⟩ := h'
  rw [hp.same_mark hq] at hy
  rw [show y = z from Subtype.ext (hy.trans hz.symm)]

theorem identifies_display (b : Bool × Bool) (y : sourceFields s Q) :
    Identifies b (display b y) (ConnectedComponents.mk y) := by
  obtain ⟨_,hs,hcenter,hcw,hocc,hQ⟩ := y.2
  let f := orient b y.val
  have he : orient b f = y := orient_twice b _
  have hsize : sizes f 0 = sizes y 0 := by simpa only [orientPt_zero] using sizes_orient b y 0
  have hm : Suitable b f 0 := by
    refine ⟨occupied_iff.2 (hsize.symm ▸ occupied_iff.1 hocc),?_,?_⟩
    · rw [he,orientPt_zero,hcenter.2]; exact zero_lt_one
    · rw [he,orientPt_zero]; exact hcw.axis
  refine ⟨(orient_sign b _).trans hs,0,hm,hsize.symm ▸ hQ,y,?_,rfl⟩
  change y.val = value b f 0
  rw [value,he,orientPt_zero,center_id hcenter]

def Names (b : Bool × Bool) (f : Coeff) : BothSigns Q → Prop :=
  Sum.elim (Identifies b f) (Identifies b f)

theorem Names.mark {k : BothSigns Q} (h : Names b f k) : ∃ p, Suitable b f p ∧ Q (sizes f p) := by
  cases k <;> obtain ⟨_,p,hp,hQ,_⟩ := h <;> exact ⟨p,hp,hQ⟩

theorem Names.unique {k l : BothSigns Q} (h : Names b f k) (h' : Names b f l) : k = l := by
  cases k <;> cases l
  · exact congrArg Sum.inl (Identifies.unique h h')
  · have h₁ : sigma f = 1 := h.1
    have h₂ : sigma f = -1 := h'.1
    linarith
  · have h₁ : sigma f = -1 := h.1
    have h₂ : sigma f = 1 := h'.1
    linarith
  · exact congrArg Sum.inr (Identifies.unique h h')

theorem names_exists (hf : f ∈ U) (h : Suitable b f p) (hQ : Q (sizes f p)) :
    ∃ k : BothSigns Q, Names b f k := by
  have aux (s : ℝ) (hs : sigma f = s) : ∃ k : CenteredComponents s Q, Identifies b f k := by
    let y : sourceFields s Q := ⟨_,h.value_mem hf hs hQ⟩
    exact ⟨ConnectedComponents.mk y,hs,p,h,hQ,y,rfl,rfl⟩
  have hs : sigma f = 1 ∨ sigma f = -1 := by unfold sigma; split_ifs <;> simp
  rcases hs with he | he
  · obtain ⟨k,hk⟩ := aux 1 he
    exact ⟨.inl k,hk⟩
  · obtain ⟨k,hk⟩ := aux (-1) he
    exact ⟨.inr k,hk⟩


def Represents (f : Coeff) : Expansion → Prop
  | .inl c => ∃ y : emptySubset, y.val = f ∧ ConnectedComponents.mk y = c
  | .inr (.inl (b,c)) => Names b f c
  | .inr (.inr (b,c)) => Names (b,b) f c

theorem Names.has_cycle {k : BothSigns Q} (h : Names b f k) : (field f).cycles ≠ ∅ := by
  obtain ⟨p,hp,_⟩ := h.mark
  exact (hp.occ.mono (fun _ hg => hg.1)).ne_empty

theorem Names.incompatible {k : BothSigns equalCounts} {l : BothSigns unequalCounts}
    (h : Names b f k) (h' : Names d f l) : False := by
  obtain ⟨p,hp,hQ⟩ := h.mark
  obtain ⟨q,hq,hQ'⟩ := h'.mark
  rw [unique_of_equal hQ hq.occ] at hQ'
  exact hQ' hQ

theorem Represents.unique {c k : Expansion} (h : Represents f c) (h' : Represents f k) : c = k := by
  rcases c with c | (⟨a,c⟩ | ⟨a,c⟩)
  · obtain ⟨y,hy,rfl⟩ := h
    rcases k with k | (⟨d,k⟩ | ⟨d,k⟩)
    · obtain ⟨z,hz,rfl⟩ := h'
      rw [show y = z from Subtype.ext (hy.trans hz.symm)]
    · exact (Names.has_cycle h' (hy ▸ y.2.2)).elim
    · exact (Names.has_cycle h' (hy ▸ y.2.2)).elim
  · change Names a f c at h
    rcases k with k | (⟨d,k⟩ | ⟨d,k⟩)
    · obtain ⟨z,hz,_⟩ := h'
      exact (h.has_cycle (hz ▸ z.2.2)).elim
    · change Names d f k at h'
      obtain ⟨p,hp,hQ⟩ := h.mark
      obtain ⟨q,hq,_⟩ := h'.mark
      rw [unique_of_equal hQ hq.occ] at hq
      have he := hp.same_bits hq
      subst d
      rw [h.unique h']
    · exact (h.incompatible h').elim
  · change Names (a,a) f c at h
    rcases k with k | (⟨d,k⟩ | ⟨d,k⟩)
    · obtain ⟨z,hz,_⟩ := h'
      exact (h.has_cycle (hz ▸ z.2.2)).elim
    · exact (Names.incompatible h' h).elim
    · change Names (d,d) f k at h'
      obtain ⟨p,hp,_⟩ := h.mark
      obtain ⟨q,hq,_⟩ := h'.mark
      rw [unique_clockwise hq.occ hp.occ hq.clockwise hp.clockwise] at hq
      have he : a = d := congrArg Prod.fst (hp.same_bits hq)
      subst d
      rw [h.unique h']

theorem represents_exists (hf : f ∈ U) : ∃ c : Expansion, Represents f c := by
  by_cases hh : (field f).cycles = ∅
  · let y : emptySubset := ⟨f,hf,hh⟩
    exact ⟨.inl (ConnectedComponents.mk y),y,rfl,rfl⟩
  obtain ⟨p,hp⟩ := cycle_occupied (Set.nonempty_iff_ne_empty.2 hh)
  by_cases he : ∃ p, occupied f p ∧ equalCounts (sizes f p)
  · obtain ⟨p,hp,he⟩ := he
    obtain ⟨b,q,ht,hc,hs⟩ := orient_source hf hp
    obtain ⟨r,hr,hr'⟩ := suitable_of_oriented hp ht hc hs
    obtain ⟨c,hc⟩ := names_exists hf hr (hr'.symm ▸ he)
    exact ⟨.inr (.inl (b,c)),hc⟩
  · have hn : ∀ p, occupied f p → unequalCounts (sizes f p) :=
      fun q hq h => he ⟨q,hq,h⟩
    obtain ⟨p,hp,hb⟩ := has_clockwise hp (hn _ hp)
    obtain ⟨b,q,ht,hc,hs⟩ := orient_clockwise hf hp hb
    obtain ⟨r,hr,_⟩ := suitable_of_oriented hp ht hc hs
    obtain ⟨c,hc⟩ := names_exists hf hr (hn _ hr.occ)
    exact ⟨.inr (.inr (b,c)),hc⟩

def decode (f : U) : Expansion := (represents_exists f.2).choose

theorem decode_spec (f : U) : Represents f (decode f) := (represents_exists f.2).choose_spec

theorem labels_exist (b : Bool × Bool) (k : BothSigns Q) :
    ∃ x : U, Names b x k ∧ ConnectedComponents.mk x = bothMap b k := by
  cases k with
  | inl c =>
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨display b y,identifies_display b y,((display_cont b).connectedComponentsMap_mk y).symm⟩
  | inr c =>
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨display b y,identifies_display b y,((display_cont b).connectedComponentsMap_mk y).symm⟩

theorem decode_witness (c : Expansion) : ∃ x, decode x = c ∧ ConnectedComponents.mk x = expand c := by
  rcases c with c | (⟨a,c⟩ | ⟨a,c⟩)
  · obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨emptyMap y,(decode_spec (emptyMap y)).unique ⟨y,rfl,rfl⟩,
      (emptyMap_cont.connectedComponentsMap_mk y).symm⟩
  · obtain ⟨x,hx,hc⟩ := labels_exist a c
    exact ⟨x,(decode_spec x).unique hx,hc⟩
  · obtain ⟨x,hx,hc⟩ := labels_exist (a,a) c
    exact ⟨x,(decode_spec x).unique hx,hc⟩

end Chambers.Affine
