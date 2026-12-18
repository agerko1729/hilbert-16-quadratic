import AscendOblique261

/-! Direct affine reach to a saddle chart of nonpositive score
from every saturated source of leading degree two with three
real infinity directions. -/
open Set
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine
open Offset (Raw)
open Bautin (Lane)
variable {x : U} {m : Plane} {p : Raw}

theorem score_down (p : Raw) : (Tests.chart (Tests.down p)).score=(Tests.chart p).score := by
  simp [FourCycles.Perko.Chart.score,Tests.chart,Tests.down]

theorem larger_direct (hz : (x.val,m)∈Lane) (hl : leadingTag x.val=2) (h₃ : angularTag x.val=3) :
    ∃ (p : Raw) (a : Plane), (p.make,a)∈Lane ∧ JoinedIn U x.val p.make ∧
      0<p.q ∧ p.q<1 ∧ (Tests.chart p).score≤0 := by
  have ha := Chart.form x.2 h₃ (by omega)
  obtain ⟨M,u,hm,hM,hj⟩ := Chart.normalize x.2 h₃ (by omega)
  have hk : leadingTag (Chart.transform x.val)=2 := (tags_eq (mk_eq_of_joined hj.joined_subtype)).2.symm.trans hl
  obtain ⟨hq,hC,_⟩ := ha.tags.resolve_left (by rintro ⟨_,_,_,h'⟩;omega)
  let c := Tests.chart (Binest.raw (Chart.transform x.val))
  have he : (rawOf c).make=Chart.transform x.val := Binest.make_raw ha.1
  have hd := (positive_definite _).mp hk
  rw [←he,spec_raw] at hd
  obtain ⟨p,N,v,hN,hl,hq,ht⟩ := larger_raw c hq hC hd
  rw [he] at hN
  have hf := lane_push hM hm hz
  rcases lt_or_gt_of_ne hN.nonsingular with hn|hn
  · have hp := hN.comp (Tests.map_down p)
    have hs : 0<Affine.determinant (Affine.compose Tests.my N) := by
      rw [det_comp]
      exact mul_pos_of_neg_of_neg (by norm_num [Tests.my,Affine.determinant,wedge]) hn
    exact ⟨Tests.down p,_,lane_push hp hs hf,hj.trans (hp.joined hs hj.target_mem),hl,hq,
      (score_down p).trans_le ht⟩
  exact ⟨p,_,lane_push hN hn hf,hj.trans (hN.joined hn hj.target_mem),hl,hq,ht⟩

theorem gap_three (h : angularTag p.make=3) : 0<p.B^2+4*(1-p.q)*p.C := by
  have hh : 0<Chambers.delta p.make := by
    by_contra hn
    change (if 0<Chambers.delta p.make then 3 else 1)=(3:ℕ) at h
    simp [hn] at h
  rw [horizontal_delta (show p.make 9=0 by simp [Raw.make])] at hh
  have hu := pos_of_mul_pos_right hh (sq_nonneg _)
  simpa [disc,kappa,beta,Raw.make] using hu

theorem larger_down (hz : (x.val,m)∈Lane) (hl : leadingTag x.val=2) (h₃ : angularTag x.val=3) :
    ∃ (p : Raw) (a : Plane), (p.make,a)∈fired ∧ 0<a.2 ∧ JoinedIn U x.val (reflect p.make) ∧
      0<p.q ∧ p.q<1 ∧ 0<p.B^2+4*(1-p.q)*p.C ∧ (Tests.chart p).score≤0 := by
  obtain ⟨p,n,h,hj,hq,hk,ht⟩ := larger_direct hz hl h₃
  have hr : Chart.Rect p.make := by simp [Chart.Rect,Raw.make]
  have he : Binest.raw p.make=p := by simp [Binest.raw,Raw.make]
  obtain ⟨he',hf,hy⟩ := rect_down hr h
  rw [he] at he' hf
  have hh := gap_three (p:=p) ((tags_eq (mk_eq_of_joined hj.joined_subtype)).1.symm.trans h₃)
  refine ⟨Tests.down p,flipY n,hf,hy,?_,hq,hk,?_,(score_down p).trans_le ht⟩
  · rwa [he',reflect_twice]
  simpa [Tests.down] using hh

end Chambers.Ascend
