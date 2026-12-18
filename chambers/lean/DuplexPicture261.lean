import DuplexIndex261
import DuplexFrames261

/-! Affine reduction of simultaneous presence in leading degree zero. -/
open Set
noncomputable section
namespace Chambers.Duplex
open Chambers.Affine Chart
open Node.Elliptic (direct_tags degree_zero)
open Offset (Raw)
variable {f g : Coeff} {m n : Plane} {p : Raw}

def Window (f : Coeff) :=
  ((f 3<0 ∨ 1<f 3) ∧ Binest.gap f < 0) ∨ 0<f 3 ∧ f 3<1 ∧ 0<f 5

theorem frame (a : Tests.At f m) (b : Tests.At f n) (hm : m≠n)
    (hi : ¬badInfinity f) (hl : leadingTag f=0) :
    ∃ M u g, 0<determinant M ∧ Pushes M u f g ∧ Rect g ∧ Window g := by
  by_cases h : angularTag f=1
  · obtain ⟨M,hM,ha⟩ := Frames.normalize hi
    let v := change M 0 f
    have hu : Pushes M 0 f v := change_spec _ _ _ hM.ne'
    have hd := opposite (a.push hu) (b.push hu) (hu.conjugacy.map.injective.ne hm)
    have hz : v 9=0 := ha.1
    have hc : v 10 ≠ 0 := by
      intro he
      simp [jac,hz,he] at hd
      exact hd.not_ge (mul_self_nonneg _)
    have hj := shear_direct hc
    have hv : Pushes (shear v) (Chart.offset v) v (process v) := change_spec _ _ _ hj.ne'
    have hx : 0<determinant (compose (shear v) M) := by rw [det_comp];exact mul_pos hj hM
    have hr := processed hc hz
    have hp := hu.comp hv
    obtain ⟨hl',ht'⟩ := direct_tags hp hi hx
    exact ⟨_,_,_,hx,hp,hr,.inl (degree_zero hr (Frames.transport hp hi) (hl'.symm.trans hl) (ht'.symm.trans h))⟩
  have ht : angularTag f = 3 := by
    unfold angularTag Binary.angularClass at h ⊢
    split at h <;> simp_all
  obtain ⟨M,hM⟩ := Frames.select_frame hi ht (by omega)
  let v := change M 0 f
  have hu : Pushes M 0 f v := change_spec _ _ _ hM.direct.ne'
  have hw := form_processed hM.normal hM.odd
  have hj := shear_direct (right_ne_zero_of_mul (sides hM.normal hM.odd).1.ne')
  have hv : Pushes (shear v) (Chart.offset v) v (process v) := change_spec _ _ _ hj.ne'
  have hx : 0<determinant (compose (shear v) M) := by rw [det_comp];exact mul_pos hj hM.direct
  have hp := hu.comp hv
  obtain ⟨hl',_⟩ := direct_tags hp hi hx
  have htag : leadingTag (process v)=0 := hl'.symm.trans hl
  obtain ⟨h₁,h₂,h₃,_⟩ := hw.tags.resolve_right (by rintro ⟨_,_,he⟩;rw [htag] at he;norm_num at he)
  exact ⟨_,_,_,hx,hp,hw.1,.inr ⟨h₁,h₂,h₃⟩⟩

theorem picture (a : Tests.At p.make m) (b : Tests.At p.make n) (hw : Window p.make)
    (hm : 0<m.2) (hn : n.2<0) (ht : tr p.make m ≠ 0 ∨ tr p.make n ≠ 0) :
    Tests.Dual p m n := by
  refine ⟨offset a b hm hn ht,?_,a,b,hm,hn⟩
  rcases hw with ⟨hi,hg⟩|hh
  · exact .inl ⟨low a b hm hn ht hi hg,hg⟩
  exact .inr hh

theorem display (a : Tests.At f m) (b : Tests.At f n) (hm : m≠n)
    (hi : ¬badInfinity f) (hl : leadingTag f=0) (ht : tr f m≠0 ∨ tr f n≠0) :
    ∃ (M : Matrix2) (u : Plane) (p : Raw), 0<determinant M ∧ Pushes M u f p.make ∧
      (Tests.Dual p (act M m+u) (act M n+u) ∨ Tests.Dual p (act M n+u) (act M m+u)) := by
  obtain ⟨M,u,g,hM,hp,hr,hw⟩ := frame a b hm hi hl
  let p := Binest.raw g
  have he : p.make=g := Binest.make_raw hr
  rw [←he] at hp hw hr
  have ha := a.push hp
  have hb := b.push hp
  have hj := opposite ha hb (hp.conjugacy.map.injective.ne hm)
  rw [Tilt.hand hr,Tilt.hand hr] at hj
  rw [←(hp.eigenvalues m).1,←(hp.eigenvalues n).1] at ht
  refine ⟨M,u,p,hM,hp,?_⟩
  rcases mul_neg_iff.mp hj with hh|hh
  · exact .inl (picture ha hb hw hh.1 hh.2 ht)
  exact .inr (picture hb ha hw hh.2 hh.1 ht.symm)

theorem pair_opp (h : Tests.Dual p m n)
    (ht : tr p.make m≠0) (ht' : tr p.make n≠0) : tr p.make m*tr p.make n<0 := by
  obtain ⟨G,hG,hS⟩ := h.top.showUp.resolve_left (by rwa [field_trace])
  obtain ⟨H,hH,hT⟩ := h.bottom.showUp.resolve_left (by rwa [field_trace])
  have ha := (h.signed.1.2 G hG hS).1
  have hb := (h.signed.2.2 H hH hT).1
  rw [field_trace] at ha hb
  have hm : (Tests.Dual.direction p)^2*(tr p.make m*tr p.make n)<0 := by
    linarith only [mul_pos ha hb]
  exact neg_of_mul_neg_right hm (sq_nonneg _)

theorem opposed (a : Tests.At f m) (b : Tests.At f n) (hm : m≠n)
    (hi : ¬badInfinity f) (hl : leadingTag f=0) (ht : tr f m≠0) (ht' : tr f n≠0) :
    tr f m*tr f n<0 := by
  obtain ⟨M,u,p,hM,hp,h⟩ := display a b hm hi hl (.inl ht)
  rw [←(hp.eigenvalues m).1] at ht ⊢
  rw [←(hp.eigenvalues n).1] at ht' ⊢
  rcases h with h|h
  · exact pair_opp h ht ht'
  rw [mul_comm];exact pair_opp h ht' ht
end Chambers.Duplex