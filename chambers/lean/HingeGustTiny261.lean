import HingeGustBright261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {x y r:ℝ}
variable {d t s k h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}
variable {e i j:ℝ} {u v:ℝ×ℝ}
open FourCycles.Focus.General (mode D4 D6 F4 F6 order)
open FourCycles.Confinement (HasRay LyapOrder)
open Rock.Reef.Lens (Little)
open Ascend.Basin.Peak (tail tail_le)
open Gust (Vec coeff raw power)
variable {p q:Vec} {G:Set Plane}

open FourCycles.Confinement.Hopf (Bands localNest band_birth)
theorem strong_varies (hf:vel f 0=0) (ht:tr f 0=0):∃ᶠg in 𝓝 f,vel g 0=0 ∧ 0<tr g 0:=by
  let P (t:ℝ):Coeff:=f+t • ![0,0,0,0,0,0,0,0,1,0,0,0]
  have hc:Continuous P:=by unfold P;fun_prop
  have hu:Tendsto P (𝓝[>] 0) (𝓝 f):=by simpa only [P,_root_.zero_smul,add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply hu.frequently;apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t (h:0<t)
  have hv (a:Fin 12):P t a=f a+t*(![0,0,0,0,0,0,0,0,1,0,0,0]:Coeff) a:=rfl
  constructor
  · simpa [vel,hom,hv] using hf
  simp [tr,hv] at ht ⊢;linarith
theorem warm_tiny (h:Land f) (ht:tr f 0=0) (hf:0<Hopf.first f 0):
    ∃R>0,∀ᶠg in 𝓝 f,vel g 0=0→0<tr g 0→∀x∈Ioo 0 R,0≤gap g 0 x:=by
  have hn:0<D4 (mode (field f) 0):=pos_of_mul_pos_right hf (by norm_num)
  have hc:=Hopf.zeroTrace ht h.room.det
  let P:=order hc (F4 _) hn.ne'
  obtain ⟨r,hr,hu⟩:=Hopf.cubic h.axis.zero ht h.room.det hf.ne'
  obtain ⟨R,hR,ha⟩:=band_birth (n:=1) P hc h.axis.1.1 hr
  have hv:Tendsto (fun g:Coeff=>(g,(0:Plane))) (𝓝 f) (𝓝 (f,0)):=tendsto_id.prodMk_nhds tendsto_const_nhds
  have hy:∀ᶠg in 𝓝 f,vel g 0=0→(0:Plane)∈(field g).good:=by
    filter_upwards [((Hopf.params.tendsto _).comp hv).eventually (FourCycles.Confinement.Hopf.near_good hc)] with g hg he
    simp only [Function.comp_apply,FourCycles.Flow.field_coefficients] at hg
    exact hg ((field_eval ..).trans he)
  refine ⟨R,hR,?_⟩
  filter_upwards [hv.eventually (hu r hr),((Hopf.params.tendsto _).comp hv).eventually ha,hy] with g hu ha hg he htr x hx
  by_contra! hh
  simp only [Function.comp_apply,FourCycles.Flow.field_coefficients] at ha
  obtain ⟨hp,hq⟩:=ha ((field_eval ..).trans he)
  have ht':=FourCycles.Confinement.source_sign (hg he) ((field_trace ..).trans_gt htr)
  obtain ⟨y,hy,hh'⟩:=((show ∀ᶠy in 𝓝[>] (0:ℝ),y∈Ioo 0 x from Ioo_mem_nhdsGT hx.1).and
    (ht'.filter_mono nhdsWithin_le_nhds)).exists
  have hb:Bands (gap g 0) 1 (-1) x:=
    (Bands.start hy.1 (mul_pos (hh' (hp y ⟨hy.1,hy.2.trans hx.2⟩)) one_pos)).next hy.2 (mul_pos_of_neg_of_neg hh neg_one_lt_zero)
  obtain ⟨G,hG,hr⟩:=encard_ne_zero.mp (zero_lt_one.trans_le (hq x hx.2 _ hb)).ne'
  have hu:Hopf.small g 0 r=∅:=(hu he).1 (mul_pos htr hf)
  have hh:G∈Hopf.small g 0 r:=⟨hG.1.1.1,hr⟩
  rw [hu] at hh
  exact hh
theorem soft_tiny (h:Land f) (ht:tr f 0=0) (hf:0<Hopf.first f 0):
    ∃R>0,∀ᶠg in 𝓝 f,vel g 0=0→tr g 0=0→∀x∈Ioo 0 R,HasRay (field g) 0 x→0≤gap g 0 x:=by
  obtain ⟨R,hR,hu⟩:=warm_tiny h ht hf
  refine ⟨R,hR,?_⟩
  filter_upwards [hu.eventually_nhds] with g hu he ht x hx ha
  by_contra! hh
  have hc:ContinuousAt (fun f:Coeff=>(f,(0:Plane))) g:=by fun_prop
  obtain ⟨f,⟨hf,ht⟩,hs,hk⟩:=((strong_varies he ht).and_eventually
    (hu.and (hc.eventually ((cont_gap he ha).eventually_lt_const hh)))).exists
  exact hk.not_ge (hs hf ht x hx)

end Ore

end Chambers.Hinge
