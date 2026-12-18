/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendLargerChart261
import FourCycles.NegativeDirections

/-! Real oriented affine version of the least-index construction. -/
open Set
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine
open Offset (Raw)
open Bautin (Lane)
variable {c : FourCycles.Perko.Chart} (i : c.IndexData)

theorem alternate_raw (hq : c.q<0) (hmin : i.t≤-c.q) (hs : i.t≤1/2) :
    ∃ (p : Raw) (M : Matrix2) (u : Plane), Pushes M u (rawOf c).make p.make ∧
      -(1/2)≤p.q ∧ p.q<0 ∧ 0≤(Tests.chart p).score := by
  have hk : 0 < 1-c.q-i.t := by linarith [i.small]
  have hm : i.r + c.D i.r ≠ 0 := by rw [i.sumD]; exact mul_ne_zero (neg_ne_zero.mpr hk.ne') i.nz
  let b := c.oblique i.r
  have he : b.q = -i.t / (1-c.q-i.t) := by
    dsimp only [b]
    rw [c.oblique_q, i.sumD, FourCycles.Perko.Chart.IndexData.r]
    have hw := i.nz
    field_simp
  have hb : b.q * (1-c.q-i.t) = -i.t := (eq_div_iff hk.ne').mp he
  have hneg : b.q < 0 := he.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos i.pos) hk)
  have hhalf : -(1/2) ≤ b.q := by rw [he, le_div_iff₀ hk]; linarith
  have hbetter : c.q ≤ b.q := by
    rw [he, le_div_iff₀ hk]
    nlinarith only [mul_nonneg (show 0 ≤ 1-c.q by linarith) (sub_nonneg.mpr hmin)]
  have hsmall : 0 ≤ 1 + b.q*(1-2*c.q) := by
    apply nonneg_of_mul_nonneg_left (b := 1-c.q-i.t) _ hk
    rw [show (1+b.q*(1-2*c.q))*(1-c.q-i.t) = (1-c.q)*(1-2*i.t) by
      linear_combination (1-2*c.q)*hb]
    exact mul_nonneg (by linarith) (by linarith)
  obtain ⟨M,u,hM⟩ := oblique_raw c i.root hm
  refine ⟨rawOf b,M,u,hM,hhalf,hneg,?_⟩
  change 0≤b.score
  have hid : b.score = (b.q-c.q)*(1+b.q*(1-2*c.q)) := by
    obtain ⟨hu,hv⟩ := c.oblique_BC i.r
    change b.B = 1 + (1-2*b.q)*c.q at hu
    change b.C = -c.q + b.q*c.q^2 at hv
    rw [FourCycles.Perko.Chart.score,hu,hv]; ring
  rw [hid]
  exact mul_nonneg (sub_nonneg.mpr hbetter) hsmall


variable {f : Coeff} {m : Plane} {x : U}

open Chart in
theorem negative_start (h : (f,m)∈Lane) (ha : leadingTag f= -2) :
    ∃ g n, (g,n)∈Lane ∧ Rect g ∧ leadingTag g= -2 ∧ JoinedIn U f g := by
  obtain ⟨M,hm,he,hj⟩ := Affine.normalize h.2.1
  let a := change M 0 f
  have hM := change_spec M 0 f hm.ne'
  have hz : a 9=0 := he.1
  have ht : leadingTag a= -2 := ((tags_eq (mk_eq_of_joined hj.joined_subtype)).2.symm).trans ha
  have hc : a 10≠0 := by
    intro hn
    have hv := Binary.negdef_iff.mp ht 1 0 (.inl one_ne_zero)
    simp [Binary.halfJac,hz,hn] at hv
  have hd := shear_direct hc
  have hp : Pushes (shear a) (offset a) a (process a) := change_spec _ _ _ hd.ne'
  have hl := hj.trans (hp.joined hd hj.target_mem)
  exact ⟨process a,_,lane_push hp hd (lane_push hM hm h),processed hc hz,
    (tags_eq (mk_eq_of_joined hl.joined_subtype)).2.symm.trans ha,hl⟩


theorem least_direct (hz : (x.val,m)∈Lane) (ha : leadingTag x.val= -2) :
    ∃ (p : Raw) (a : Plane), (p.make,a)∈Lane ∧ JoinedIn U x.val p.make ∧
      -(1/2)≤p.q ∧ p.q<0 ∧ 0≤(Tests.chart p).score := by
  obtain ⟨g,a,hf,hr,hk,hj⟩ := negative_start hz ha
  let c := Tests.chart (Binest.raw g)
  have he : (rawOf c).make=g := Binest.make_raw hr
  have hd := (negative_definite _).mp hk
  rw [←he,spec_raw] at hd
  obtain ⟨hq,hC⟩ := c.negative_coefficients hd
  obtain ⟨i⟩ := c.indexData hq hC
  obtain ⟨j,hi⟩ : ∃ j : c.IndexData, j.t ≤ 1/2 := by
    rcases le_or_gt i.t (1/2) with hl|hr
    · exact ⟨i,hl⟩
    exact ⟨i.exchange,show 1-i.t≤1/2 by linarith⟩
  rcases le_or_gt j.t (-c.q) with hl|hr
  swap
  · refine ⟨rawOf c,a,by rwa [he],by rwa [he],show -(1/2)≤c.q by linarith,hq,?_⟩
    change 0≤c.score
    rw [j.score]
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  obtain ⟨p,N,v,hN,hl,hq,ht⟩ := alternate_raw j hq hl hi
  rw [he] at hN
  rcases lt_or_gt_of_ne hN.nonsingular with hn|hn
  · have hp := hN.comp (Tests.map_down p)
    have hs : 0<Affine.determinant (Affine.compose Tests.my N) := by
      rw [det_comp]
      exact mul_pos_of_neg_of_neg (by norm_num [Tests.my,Affine.determinant,wedge]) hn
    exact ⟨Tests.down p,_,lane_push hp hs hf,hj.trans (hp.joined hs hj.target_mem),hl,hq,
      ht.trans_eq (score_down p).symm⟩
  exact ⟨p,_,lane_push hN hn hf,hj.trans (hN.joined hn hj.target_mem),hl,hq,ht⟩

theorem least_down (hz : (x.val,m)∈Lane) (ha : leadingTag x.val= -2) :
    ∃ (p : Raw) (a : Plane), (p.make,a)∈fired ∧ 0<a.2 ∧ JoinedIn U x.val (reflect p.make) ∧
      -(1/2)<p.q ∧ p.q<0 ∧ 0≤(Tests.chart p).score := by
  obtain ⟨p,n,h,hj,hq,hk,ht⟩ := least_direct hz ha
  have hr : Chart.Rect p.make := by simp [Chart.Rect,Raw.make]
  have he : Binest.raw p.make=p := by simp [Binest.raw,Raw.make]
  obtain ⟨he',hf,hy⟩ := rect_down hr h
  rw [he] at he' hf
  have hm : n∈(field p.make).marks := by
    change ((field p.make).nest n).Nonempty
    by_contra! h₀
    have hs : 3≤((field p.make).nest n).encard := h.2.2.2
    rw [h₀] at hs
    norm_num at hs
  have hu : 0<tr p.make n := by simpa using h.1.2
  rw [Tests.spec] at hm
  rw [←field_trace,Tests.spec] at hu
  have hne := (Tests.chart p).half_ne hm hu.ne' ht
  refine ⟨Tests.down p,flipY n,hf,hy,?_,lt_of_le_of_ne hq hne.symm,hk,ht.trans_eq (score_down p).symm⟩
  rwa [he',reflect_twice]

end Chambers.Ascend
