import BinestShape261
import TestFree261
import EllipticFrame261

/-! Pair comparisons at fields which need not themselves be regular. 
Presence requires either a surrounding periodic orbit or zero trace. -/
open Set
noncomputable section
namespace Chambers.Duplex
open Chambers.Affine
open FourCycles (Surrounds)
open Offset (Raw)
variable {f g : Coeff} {m n : Plane} {p : Raw}

theorem good (h : Tests.At f m) : m ∈ (field f).good := by
  have hz := (field_eval f m).trans h.zero
  rcases h.showUp with he|⟨G,hG,hs⟩
  · exact ⟨hz,by rw [he,field_det];linarith only [h.det]⟩
  obtain ⟨u,hu,_,he⟩ := FourCycles.periodic_orbit_mark hG
  exact (he m hz hs).symm ▸ hu

theorem opposite (a : Tests.At f m) (b : Tests.At f n) (h : m ≠ n) :
    (jac f m).1.2*(jac f n).1.2 < 0 := by
  have ht := FourCycles.good_opposite (good a) (good b) h
  unfold field FourCycles.Poly.dx at ht
  unfold jac; linarith only [ht]

open FourCycles.Perko.Chart in
theorem root (h : Tests.At p.make m) (hy : m.2 ≠ 0) :
    ∃ r : ℝ, 0 < r*m.2 ∧ p.B*r^2+p.d*r-(1+2*p.q)*p.g = 0 := by
  have ha := h.showUp
  rcases ha with he|ha
  · have hh := congrArg Prod.snd h.zero
    rw [field_trace] at he
    simp [tr,Raw.make] at he
    simp [vel,hom,Raw.make] at hh
    exact ⟨m.2,mul_self_pos.mpr hy,by linear_combination m.2*he - (1+2*p.q)*hh⟩
  rw [Tests.spec] at ha
  obtain ⟨_,⟨z,hz,hm,⟨T,hT,hp⟩,rfl⟩,hs⟩ := ha
  let L : FourCycles.Loop (Tests.chart p).field := ⟨z,hz,hm,T,hT,hp⟩
  obtain ⟨s,he⟩ := damping_zero L
  have ht := frame.surrounds_level (L:=L) hs
  simp only [height] at ht
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := ht
  refine ⟨y L s,?_,?_⟩
  · rcases half_plane L with h|h
    · exact mul_pos (h s) ((h l).trans hl)
    exact mul_pos_of_neg_of_neg (h s) (hr.trans (h r))
  unfold damping at he
  have hn := y_ne_zero L s
  field_simp at he
  change (Tests.chart p).B*(y L s)^2+(Tests.chart p).d*(y L s)-(1+2*(Tests.chart p).q)*(Tests.chart p).g = 0
  linarith only [he]

theorem offset (a : Tests.At p.make m) (b : Tests.At p.make n)
    (hm : 0<m.2) (hn : n.2<0) (ht : tr p.make m ≠ 0 ∨ tr p.make n ≠ 0) :
    0<p.N := by
  obtain ⟨r,hr,he⟩ := root a hm.ne'
  obtain ⟨s,hs,hf⟩ := root b hn.ne
  have hr := pos_of_mul_pos_left hr hm.le
  have hs := neg_of_mul_pos_left hs hn.le
  have hsum := (mul_eq_zero.mp (show (r-s)*(p.B*(r+s)+p.d)=0 by
    linear_combination he-hf)).resolve_left (sub_pos.mpr (hs.trans hr)).ne'
  have hprod : (1+2*p.q)*p.g=p.B*(-s)*r := by linear_combination r*hsum-he
  have hb : p.B ≠ 0 := by
    intro hb
    have hj {u : Plane} (hz : vel p.make u=0) (hu : u.2≠0) : tr p.make u=0 := by
      have h := congrArg Prod.snd hz
      simp [vel,hom,Raw.make] at h
      have hc : tr p.make u*u.2=0 := by
        simp only [hb,zero_mul,zero_add] at hsum hprod
        simp [tr,Raw.make,hb,hsum,-mul_eq_zero]
        linear_combination (1+2*p.q)*h-hprod
      exact (mul_eq_zero.mp hc).resolve_right hu
    exact ht.elim (fun he => he (hj a.zero hm.ne')) (fun he => he (hj b.zero hn.ne))
  change 0 < p.B*(1+2*p.q)*p.g
  rw [mul_assoc,hprod]
  linarith only [mul_pos (sq_pos_of_ne_zero hb) (mul_pos (neg_pos.mpr hs) hr)]
end Chambers.Duplex