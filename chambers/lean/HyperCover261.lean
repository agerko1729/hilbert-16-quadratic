import HyperGlue261

/-! Exhaustion in the three-direction chart and separation
by the intrinsic marked-abscissa labels. -/
open Set
noncomputable section
namespace Chambers.Duet.Hyper
open Chambers.Chart
variable {f g : Coeff} {p q : Plane} {a b : ℝ} {n : ℕ}

theorem label (h : JoinedIn U f g) : ink f = ink g :=
  ink_eq (a:=⟨f,h.source_mem⟩) (b:=⟨g,h.target_mem⟩) (Node.component_of_joined h)

theorem prof (hu : f ∈ U) (h : Pair f p q) (hc : Form f) (he : leadingTag f = 2-(n:ℤ)) :
    profile f = (3,n,1,1) := by
  have hs : (Zeros.sources f).ncard = 1 := by simp [h.sources]
  have ht : (Zeros.sinks f).ncard = 1 := by simp [h.sinks]
  have hi := (Zeros.profile_index hu).2
  have hh : (Zeros.saddles f).ncard = n := by omega
  simp [profile,Zeros.counts,hc.infty.2,hs,ht,hh]

theorem Via.high {x y : ℝ} (h : Via f 1 a x y) : profile f = (3,0,1,1) := by
  obtain ⟨g,hj,_,hc,hk,_,p,q,hp,_⟩ := h
  rw [joined_profile hj]
  apply prof hj.target_mem hp hc
  rcases hc.tags with he|he
  · linarith only [he.2.1,hk]
  exact he.2.2

theorem Via.low {x y : ℝ} (h : Via f (-1) a x y) : profile f = (3,2,1,1) := by
  obtain ⟨g,hj,_,hc,hk,_,p,q,hp,_⟩ := h
  rw [joined_profile hj]
  apply prof hj.target_mem hp hc
  rcases hc.tags with he|he
  · exact he.2.2.2
  linarith only [he.1,hk]

theorem ink_read_low (h : f ∈ U) (hc : Form f) (he : profile f = (3,2,1,1)) : ink f = mixed f := by
  rw [ink_read h hc,he]
  simp [Mixed,Double,Triple]

theorem unitOne : Unit 1 := .inl rfl
theorem unitNeg : Unit (-1) := .inr rfl

theorem large_profile : profile large = (3,0,1,1) := (large_direct unitOne).high
theorem small_profile : profile small = (3,2,1,1) := (small_direct unitOne).low

theorem small_label : ink small = 0 := by
  rw [ink_read_low easy_small.regular easy_small.form small_profile,mixed,ite_eq_right]
  intro h
  have hv := easy_small.pair.source
  have he := h R ⟨hv.1,hv.2.1⟩
  exact (mul_pos (by norm_num [R]) hv.2.2).not_gt he

theorem Unit.reverse_profile (h : Unit a) : profile (reversed a) = (3,2,1,1) := (small_reverse h).low

theorem Unit.reverse_label (h : Unit a) : ink (reversed a) = if 0 < a then 1 else 2 := by
  let w := reverseData a
  let g := reversed a
  have hN : Tilt.Nodes g w.p w.q := h.valid.nodes
  have hb : Back g := by
    intro z hz
    rcases hN.pair.positive hz.1 hz.2.le with rfl|rfl
    · exact mul_neg_of_neg_of_pos (by norm_num [w,Data.p,reverseData,pt]) hN.pair.source.2.2
    exact mul_neg_of_pos_of_neg (by norm_num [w,Data.q,reverseData,pt]) hN.pair.sink.2.2
  have he : g 6 = a := by
    change w.chosen 6 = a
    rw [Data.chosen,Tilt.spec w.rectangular]; rfl
  change ink g = _
  rw [ink_read_low hN.regular hN.form h.reverse_profile,mixed,ite_eq_left hb,he]

theorem exhaust (h : f ∈ U) (hv : Wheel.NoOrbit f) (he : profile f = (3,n,1,1)) :
    JoinedIn U f large ∨ JoinedIn U f small ∨ ∃ a, Unit a ∧ JoinedIn U f (reversed a) := by
  obtain ⟨p,q,hp⟩ := find h (congrArg (fun r => r.2.2.1) he) (congrArg (fun r => r.2.2.2) he)
  obtain ⟨g,hj,hc,ha,p,q,hp⟩ := reduce h (congrArg Prod.fst he) hp
  have hs := extract hp hj.target_mem hc ha
  obtain ⟨a,hA,ha⟩ := unit_sign ha
  have hm (k x y : ℝ) (hk : 0 < k*(g 3-1)) (hx : 0 < x*p.1) (hy : 0 < y*q.1) : Via f k a x y :=
    ⟨g,hj,vacancy hj hv,hc,hk,ha,p,q,hp,hx,hy⟩
  rcases hs.side with hk|hk
  · right
    have hK : 0 < (-1:ℝ)*(g 3-1) := by have h' : g 3 < 1 := hk.1; linarith only [h']
    obtain ⟨x,hx,hx'⟩ := unit_sign (show p.1 ≠ 0 from hs.hx)
    obtain ⟨y,hy,hy'⟩ := unit_sign (show q.1 ≠ 0 from hs.hy)
    have h' := hm _ _ _ hK hx' hy'
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact .inl (h'.joined (small_positive hA))
    · exact .inl (h'.joined (small_direct hA))
    · exact .inr ⟨a,hA,h'.joined (small_reverse hA)⟩
    · exact .inl (h'.joined (small_negative hA))
  left
  have hK : 0 < (1:ℝ)*(g 3-1) := by have h' : 1 < g 3 := hk.1; linarith only [h']
  rcases mul_neg_iff.mp (show p.1*q.1 < 0 from hk.2.1) with hd|hd
  · exact (hm 1 1 (-1) hK (by simpa using hd.1) (by simpa using hd.2)).joined (large_direct hA)
  exact (hm 1 (-1) 1 hK (by simpa using hd.1) (by simpa using hd.2)).joined (large_reverse hA)

end Chambers.Duet.Hyper
