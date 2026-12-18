import AscendLargerSide261
import AscendReverse261
import CrowdLayers261

/-! The larger saddle chart, with arbitrary occupied clockwise source.
    The equality of the two projective saddle indices can be removed
    while fixing the source and both counts. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open Chambers.Affine
open Offset (Raw)
variable {x : U} {m : Plane} {p : Raw} {f g : Coeff}
variable {n : ℕ∞ × ℕ∞}

structure Source (n : ℕ∞ × ℕ∞) (f : Coeff) (m : Plane) : Prop where
  zero : vel f m=0
  warm : 0<tr f m
  reg : f∈U
  size : sizes f m=n

def Low (n : ℕ∞ × ℕ∞) (f : Coeff) (m : Plane) := Source n f m ∧ CW f m

theorem push {M : Matrix2} {v : Plane} (hp : Pushes M v f g) (hd : 0<Affine.determinant M)
    (h : Low n f m) : Low n g (act M m+v) := by
  exact ⟨⟨by rw [hp.forward,h.1.zero,act_zero],by rw [(hp.eigenvalues m).1];exact h.1.warm,
    (hp.joined hd h.1.reg).target_mem,(hp.sizes_eq _).symm.trans h.1.size⟩,hp.rotation hd h.2⟩

theorem larger_direct (hz : Low n x.val m) (hl : leadingTag x.val=2) (h₃ : angularTag x.val=3) :
    ∃ (p : Raw) (a : Plane), Low n p.make a ∧ JoinedIn U x.val p.make ∧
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
  have hf := push hM hm hz
  rcases lt_or_gt_of_ne hN.nonsingular with hn|hn
  · have hp := hN.comp (Tests.map_down p)
    have hs : 0<Affine.determinant (Affine.compose Tests.my N) := by
      rw [det_comp]
      exact mul_pos_of_neg_of_neg (by norm_num [Tests.my,Affine.determinant,wedge]) hn
    exact ⟨Tests.down p,_,push hp hs hf,hj.trans (hp.joined hs hj.target_mem),hl,hq,
      (score_down p).trans_le ht⟩
  exact ⟨p,_,push hN hn hf,hj.trans (hN.joined hn hj.target_mem),hl,hq,ht⟩


theorem upper (hz : Low n x.val m) (hl : leadingTag x.val=2) (h₃ : angularTag x.val=3) :
    ∃ (p : Raw) (a : Plane), Source n p.make a ∧ 0<a.2 ∧ JoinedIn U x.val (reflect p.make) ∧
      0<p.q ∧ p.q<1 ∧ 0<p.B^2+4*(1-p.q)*p.C ∧ (Tests.chart p).score≤0 := by
  obtain ⟨p,b,⟨h,hc⟩,hj,hq,hk,ht⟩ := larger_direct hz hl h₃
  have he : (Tests.down p).make=reflect p.make := by
    ext i;fin_cases i <;> simp [Raw.make,Tests.down,reflect]
  have hy : b.2<0 := by simpa [wedge,act,jac,Raw.make] using hc (1,0) (by simp)
  have hh := gap_three (p:=p) ((tags_eq (mk_eq_of_joined hj.joined_subtype)).1.symm.trans h₃)
  refine ⟨Tests.down p,flipY b,?_,neg_pos.mpr hy,?_,hq,hk,?_,(score_down p).trans_le ht⟩
  · rw [he]
    exact ⟨mirror_mark _ _ h.zero,by rw [reflect_tr];exact h.warm,(reflect_U _).mpr h.reg,
      (sizes_reflect _ _).symm.trans h.size⟩
  · rwa [he,reflect_twice]
  simpa [Tests.down] using hh

theorem varies (h : Source n p.make m) :
    ∀ᶠ b in 𝓝 p.C, Source n (varyC p m b).make m ∧ JoinedIn U p.make (varyC p m b).make := by
  have hc : Tendsto (fun b => (varyC p m b).make) (𝓝 p.C) (𝓝 p.make) := by
    simpa [varyC_eq] using (varyC_cont p m).tendsto p.C
  have hv : Continuous (fun f => tr f m) := by unfold tr;fun_prop
  have ht : 0<tr p.make m := by simpa using h.warm
  have hz := (Capture.upper p.make h.reg).mark h.reg h.zero
  filter_upwards [hc.eventually (Duet.Hyper.near_join h.reg),
    ((hv.tendsto _).comp hc).eventually (Ioi_mem_nhds ht),
    (hc.prodMk_nhds tendsto_const_nhds).eventually hz] with b hb ht hz
  have he := (varyC_eval p m b).trans h.zero
  refine ⟨⟨he,ht,hb.target_mem,?_⟩,hb⟩
  rw [hz he]
  exact h.size

theorem larger_c (h : Source n p.make m) (hq : 0<p.q) (hk : p.q<1)
    (hg : 0<p.B^2+4*(1-p.q)*p.C) (hs : (Tests.chart p).score≤0) :
    ∃ c, 0<p.B^2+4*(1-p.q)*c ∧ (Tests.chart (varyC p m c)).score<0 ∧
      Source n (varyC p m c).make m ∧ JoinedIn U p.make (varyC p m c).make := by
  have hu : Continuous (fun c : ℝ => p.B^2+4*(1-p.q)*c) := by fun_prop
  have ht := (hu.continuousAt.eventually_mem (Ioi_mem_nhds hg)).and (varies h)
  obtain ⟨c,hc,hg,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    (ht.filter_mono (show 𝓝[<] p.C≤𝓝 p.C from nhdsWithin_le_nhds))).exists
  refine ⟨c,hg,?_,h₁,h₂⟩
  apply lt_of_lt_of_le _ hs
  change (1-p.q)*(1+2*p.q)^2*c+p.q*(1+p.q)*p.B^2<(1-p.q)*(1+2*p.q)^2*p.C+p.q*(1+p.q)*p.B^2
  exact add_lt_add_left (mul_lt_mul_of_pos_left hc (by positivity)) _

end Chambers.Ascend.Duets
