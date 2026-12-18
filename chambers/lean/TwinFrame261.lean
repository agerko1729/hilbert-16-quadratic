import Twin261
import Duet261

/-! Reduction of an arbitrary pair of affine sources, without
restriction on the other equilibria. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin
open Chambers.Affine Wheel
open Zeros (sources)
open Duet (L R)
variable {f g : Coeff} {p q u : Plane} {M : Matrix2}

theorem source_push (hp : p ∈ sources f) (he : Pushes M u f g) : act M p+u ∈ sources g :=
  ⟨(frame_zeros he _).2 hp.1, (he.eigenvalues p).2.symm ▸ hp.2.1,(he.eigenvalues p).1.symm ▸ hp.2.2⟩

theorem center_frame (hf : f ∈ U) (hp : p ∈ sources f) (hq : q ∈ sources f) (hne : q ≠ p) :
    ∃ g, JoinedIn U f g ∧ L ∈ sources g ∧ R ∈ sources g ∧ ∃ M u, Pushes M u f g := by
  let v := q-p
  let r := 2 / Affine.sq v
  let M : Matrix2 := ((r*v.1,-r*v.2),(r*v.2,r*v.1))
  let u := L-act M p
  have hv : 0 < Affine.sq v := sq_pos (sub_ne_zero.mpr hne)
  have hr : 0 < r := div_pos two_pos hv
  have hd : 0 < determinant M := by
    rw [show determinant M = r^2*Affine.sq v by simp [M,determinant,wedge,Affine.sq]; ring]
    exact mul_pos (sq_pos_of_pos hr) hv
  have hm := change_spec M u f hd.ne'
  refine ⟨_,hm.joined hd hf,?_⟩
  have he : act M v = (2,0) := by
    rw [show act M v = (r*Affine.sq v,0) by ext <;> simp [act,M,Affine.sq] <;> ring,
      show r*Affine.sq v = 2 from div_mul_cancel₀ _ hv.ne']
  have ha : act M p+u = L := by unfold u; abel
  have hb : act M q+u = R := by
    rw [show act M q+u = act M v+L by unfold v u; rw [act_sub]; abel,he]
    norm_num [L,R]
  exact ⟨ha ▸ source_push hp hm,hb ▸ source_push hq hm,M,u,hm⟩

theorem erect_frame (hf : f ∈ U) (hp : L ∈ sources f) (hq : R ∈ sources f) :
    ∃ g, JoinedIn U f g ∧ L ∈ sources g ∧ R ∈ sources g ∧ g 3 = 0 ∧ 0 < g 9 ∧ ∃ M u, Pushes M u f g := by
  have hn := Chart.same_secant (show L ∈ Chart.marks f from ⟨hp.1,hp.2.1⟩)
    (show R ∈ Chart.marks f from ⟨hq.1,hq.2.1⟩) (by norm_num [L,R]) (mul_pos hp.2.2 hq.2.2)
  have hv : f 9 ≠ 0 := by intro he; apply hn; simp [ang,hom,L,R,he]
  have hh : ∃ i:ℝ, i^2 = 1 ∧ 0 < i*f 9 := by
    rcases lt_or_gt_of_ne hv with h|h
    · exact ⟨-1,by norm_num,by simpa using h⟩
    exact ⟨1,by norm_num,by simpa using h⟩
  obtain ⟨i,hi,hh⟩ := hh
  let M : Matrix2 := ((i,0),(-i*f 3/f 9,i))
  have hd : 0 < determinant M := by simp [determinant,wedge,M,←pow_two,hi]
  let g := change M 0 f
  have ht : Pushes M 0 f g := change_spec _ _ _ hd.ne'
  have ha := source_push hp ht
  have hb := source_push hq ht
  have hu : L ∈ sources g ∧ R ∈ sources g := by
    rcases sq_eq_one_iff.mp hi with hz|hz
    · simpa [hz,M,act,L,R] using And.intro ha hb
    simpa [hz,M,act,L,R] using And.intro hb ha
  have he := ht.boundary (1,0)
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  simp [act,M,hom,hi] at he₁ he₂
  refine ⟨g,ht.joined hd hf,hu.1,hu.2,?_,?_,M,0,ht⟩
  · field_simp [hv] at he₁
    nlinarith only [he₁,hi]
  nlinarith only [he₂,hi,hh]

theorem extract (hp : L ∈ sources f) (hq : R ∈ sources f) (hz : f 3 = 0) (hv : 0 < f 9) :
    ∃ a : Pair, ∃ e, a.Good ∧ |a.β| < e ∧ f = a.form e := by
  have ha : vel f L = 0 := hp.1
  have hb : vel f R = 0 := hq.1
  simp [vel,hom,L,R,hz,Prod.ext_iff] at ha hb
  have h0 : f 0 = 0 := by linarith only [ha.1,hb.1]
  have h1 : f 1 = 0 := by linarith only [ha.1,hb.1]
  have h6 : f 6 = -f 9 := by linarith only [ha.2,hb.2]
  have h7 : f 7 = 0 := by linarith only [ha.2,hb.2]
  have hx := hp.2.1
  have hy := hq.2.1
  simp [det,L,R,hz,h1,h7] at hx hy
  have hx' : 0 < f 2-f 4 := pos_of_mul_pos_left (by linarith only [hx]) hv.le
  have hy' : f 2+f 4 < 0 := neg_of_mul_neg_left (by linarith only [hy]) hv.le
  have h4 : 0 < -f 4 := by linarith only [hx',hy']
  let a : Pair := ⟨-f 4,f 9,f 2/(-f 4),f 5/(-f 4),f 10,f 11⟩
  have hρ : a.ρ^2 < 1 := by
    have he : a.ρ < 1 := (div_lt_one h4).2 (by linarith only [hy'])
    have ht : -1 < a.ρ := (lt_div_iff₀ h4).2 (by linarith only [hx'])
    linarith only [mul_pos (sub_pos.mpr he) (sub_pos.mpr ht)]
  have he : f = a.form (f 8) := by
    funext i; fin_cases i <;> simp [a,Pair.form,h0,h1,h6,h7,hz]
    all_goals field_simp [neg_ne_zero.mp h4.ne']
  refine ⟨a,f 8,⟨h4,hv,hρ⟩,?_,he⟩
  have hx := hp.2.2
  have hy := hq.2.2
  simp [tr,h1,hz,L,R] at hx hy
  change |f 10| < f 8
  rw [abs_lt]; constructor <;> linarith only [hx,hy]

theorem normalize_frame (hf : f ∈ U) (hs : 2 ≤ (sources f).ncard) :
    ∃ (a : Pair) (e : ℝ), a.Good ∧ |a.β| < e ∧ JoinedIn U f (a.form e) ∧ ∃ M u, Pushes M u f (a.form e) := by
  have hn : (sources f).Nonempty := by
    by_contra h; simp [not_nonempty_iff_eq_empty.mp h] at hs
  obtain ⟨p,hp⟩ := hn
  have hh : ∃ q ∈ sources f, q ≠ p := by
    by_contra! h
    have he := ncard_le_ncard (show sources f ⊆ {p} from h)
    rw [ncard_singleton] at he; omega
  obtain ⟨q,hq,hne⟩ := hh
  obtain ⟨g,hg,hp,hq,M,u,hM⟩ := center_frame hf hp hq hne
  obtain ⟨k,hk,hp,hq,hz,hv,N,v,hN⟩ := erect_frame hg.target_mem hp hq
  obtain ⟨a,e,ha,he,rfl⟩ := extract hp hq hz hv
  exact ⟨a,e,ha,he,hg.trans hk,_,_,hM.comp hN⟩

theorem normalize (hf : f ∈ U) (hs : 2 ≤ (sources f).ncard) :
    ∃ (a : Pair) (e : ℝ), a.Good ∧ |a.β| < e ∧ JoinedIn U f (a.form e) := by
  obtain ⟨a,e,ha,he,hj,_⟩ := normalize_frame hf hs
  exact ⟨a,e,ha,he,hj⟩

end Chambers.Twin
