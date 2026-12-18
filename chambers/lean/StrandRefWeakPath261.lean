/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberWeakPath.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefNegativeAction261
import StrandRefWeakWall261

/-! Motion along the common order-two surface. A and C
    increase; e and j are adjusted to retain both weak
    equalities. The deformation strictly reduces the
    connection pressure and opens an opposite collision. -/
namespace ChamberWeakPath
noncomputable section
open Set Filter MeasureTheory FourCycles ChamberWeakWall ChamberPressure ChamberBranches
open ChamberResponse (yA ye yj deltaA actionA)
open ChamberNegativeRank (total mean)
open ChamberLoopBarrier (mass first r)
open ChamberTimeIntegral (Column)
open scoped Topology
variable {p : Params} {u l b y : ℝ} {w : ℝ → ℝ}

def ew (p : Params) (a c : ℝ) :=
  (1-a)*(c+(1+p.q)*p.t^2)-p.k*(c+p.γ/p.k)*(1+a)^2/(p.k-p.q*a)
def jh (p : Params) (a c e : ℝ) := (1+p.q)*p.t^2-c*a^2-e*a
def X (p : Params) := p.k*p.θ*((1+2*p.q)*(1+p.A)-5) / ((p.k-p.q*p.A)^2*(-yA p))
def E (p : Params) (x : ℝ) := ye p/yA p-X p-x*(p.A+eta p)
def J (p : Params) (x : ℝ) := -(2*p.C*p.A+p.e)-x*p.A^2-p.A*E p x
def curve (p : Params) (x s : ℝ) : Params :=
  let a := p.A+s
  let c := p.C+x*s
  let e := ew p a c
  ⟨p.q,c,a,e,jh p a c e⟩

variable (H : Wall p)
include H

theorem pos : 0 < p.k-p.q*p.A := by
  have hh := H.ceiling
  unfold Params.p Params.k at hh
  rw [div_lt_iff₀ (by linarith only [H.apos])] at hh
  unfold Params.k;linarith only [hh]

theorem negative : yA p < 0 := by
  have hh := H.star
  unfold Params.pStar Params.k Params.p at hh
  have hA : 2 < p.A := by
    have ht : 2/3 < p.A/(1+p.A) := by linarith only [H.hi,hh]
    rw [lt_div_iff₀ (by linarith only [H.apos])] at ht
    linarith only [ht]
  exact ChamberResponse.ascending hA H.hi

theorem xpos : 0 < X p := by
  have hp := H.apos
  have hk := H.kpos
  have hβ := H.bp
  have hφ := sub_pos.mpr H.phi
  have hm := sub_pos.mpr H.ceiling
  have ht : 0 < p.θ := by rw [H.cubic];unfold Params.f;positivity
  have hs := H.star
  unfold Params.pStar Params.k Params.p at hs
  rw [lt_div_iff₀ (by positivity)] at hs
  have hh : 0 < (1+2*p.q)*(1+p.A)-5 := by linarith only [hs]
  have hd := pos H
  have hv := neg_pos.mpr (negative H)
  unfold X;positivity

theorem target : 0 < eta p ∧ eta p=p.k*(1+p.A)^2/(p.k-p.q*p.A)-1 := by
  have hd := H.shape.m0
  have hb := H.shape.p0
  have hφ := sub_pos.mpr H.phi
  have ha := H.apos
  have h₀ := pos H
  unfold eta ChamberSecant.target ChamberSecant.A
  refine ⟨by positivity,?_⟩
  field_simp [h₀.ne',mul_comm p.A p.q]
  unfold ChamberSecant.m Params.p Params.k
  field_simp;ring

theorem values : p.e=ew p p.A p.C ∧ p.j=jh p p.A p.C p.e := by
  have ha := H.apos
  have hp := H.q2
  have hk := H.kpos
  have hd := pos H
  have hr := H.root
  rw [p.R_at_A ha.ne' hp.ne'] at hr
  refine ⟨?_,by unfold jh;linarith only [hr]⟩
  rw [p.interpolate_e ha hp.ne',H.zero]
  unfold ew
  rw [←Saddle.theta_eq,H.cubic]
  unfold Params.f Params.p
  field_simp;unfold Params.k;ring

theorem at_zero (x : ℝ) : curve p x 0=p := by
  unfold curve
  simp only [add_zero,mul_zero,←(values H).1,←(values H).2]

theorem moving (x : ℝ) :
    HasDerivAt (fun s => (curve p x s).A) 1 0 ∧
    HasDerivAt (fun s => (curve p x s).C) x 0 ∧
    HasDerivAt (fun s => (curve p x s).e) (E p x) 0 ∧
    HasDerivAt (fun s => (curve p x s).j) (J p x) 0 := by
  let a := (hasDerivAt_id' (0:ℝ)).const_add p.A
  have c : HasDerivAt (fun s => p.C+x*s) x 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_mul x).const_add p.C
  have hd := pos H
  have hv := negative H
  have he : HasDerivAt (fun s => (curve p x s).e) (E p x) 0 := by
    let m := (a.const_sub 1).fun_mul (c.add_const ((1+p.q)*p.t^2))
    let n := ((c.add_const (p.γ/p.k)).const_mul p.k).fun_mul ((a.const_add 1).fun_pow 2)
    let o := (a.const_mul p.q).const_sub p.k
    refine (m.fun_sub (n.fun_div o (by simpa only [add_zero] using hd.ne'))).congr_deriv ?_
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,add_zero,mul_zero,mul_one]
    have hp := H.apos
    have hk := H.kpos
    have hq := H.q2
    unfold E X ye
    rw [(target H).2,(values H).1,Saddle.theta_eq]
    unfold ew
    field_simp [hv.ne,hd.ne']
    unfold yA Params.γ Params.t
    field_simp [hq.ne',mul_comm p.q 2]
    unfold Params.k;ring
  refine ⟨a,c,he,?_⟩
  refine (((c.fun_mul (a.fun_pow 2)).const_sub ((1+p.q)*p.t^2)).fun_sub (he.fun_mul a)).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,add_zero,mul_zero,mul_one,at_zero H]
  unfold J;ring


private theorem at_point (x s : ℝ) (ha : 0 < (curve p x s).A)
    (hc : 0 < (curve p x s).C) (ht : 0 < (curve p x s).θ)
    (hh : p.pStar < (curve p x s).p) (hl : (curve p x s).p < p.k) :
    Wall (curve p x s) := by
  let g := curve p x s
  have hq : g.q=p.q := rfl
  have hq₀ : 1+2*g.q≠0 := H.q2.ne'
  have hke : g.k=p.k := rfl
  have he : g.e=ew g g.A g.C := rfl
  have hj : g.j=jh g g.A g.C g.e := rfl
  have hs : g.α=0 := by
    unfold Params.α
    rw [g.R_at_A ha.ne' hq₀,hj]
    unfold jh;ring
  have hφ : g.p<1 := (div_lt_one (by linarith only [ha])).mpr (by linarith only [])
  have hlim : g.p<g.k := hl
  have hp := sub_pos.mpr hφ
  have hf := sub_pos.mpr hlim
  have hk : 0 < g.k := H.kpos
  have hi : 0 < g.f g.p := by unfold Params.f;positivity
  have hA : 0 < g.A := ha
  have hd : 0 < g.k-g.q*g.A := by
    unfold Params.p Params.k at hlim
    rw [div_lt_iff₀ (by positivity)] at hlim
    unfold Params.k;linarith only [hlim]
  have hb : g.θ=g.β*g.f g.p := by
    have hh := g.interpolate_e hA hq₀
    rw [hs,he,ew,←Saddle.theta_eq] at hh
    have hg : g.β=g.k*g.θ*(1+g.A)^2/(g.k-g.q*g.A) := by linarith only [hh]
    rw [hg]
    unfold Params.f Params.p
    field_simp [hd.ne',mul_comm g.A g.q];unfold Params.k;ring
  have hu : 0 < g.β := pos_of_mul_pos_left (hb ▸ ht) hi.le
  exact ⟨ha,H.nz,H.lo,H.hi,hc,hu,hs,hb,hh,hl⟩

theorem retains (x : ℝ) : ∀ᶠ s in 𝓝 0, Wall (curve p x s) := by
  let a (s : ℝ) := (curve p x s).A
  let c (s : ℝ) := (curve p x s).C
  let t (s : ℝ) := (curve p x s).θ
  let m (s : ℝ) := (curve p x s).p
  have ht : 0 < p.θ := by
    have h₀ := H.kpos
    have h₁ := sub_pos.mpr H.phi
    have h₂ := sub_pos.mpr H.ceiling
    have h₃ := H.bp
    rw [H.cubic];unfold Params.f;positivity
  have ha : ContinuousAt a 0 := (moving H x).1.continuousAt
  have hc : ContinuousAt c 0 := (moving H x).2.1.continuousAt
  have htc : ContinuousAt t 0 := hc.add continuousAt_const
  have hmc : ContinuousAt m 0 := ha.div (continuousAt_const.add ha)
    (by change 1+(p.A+0)≠0; linarith only [H.apos])
  have h₀ : 0<a 0 := by unfold a;rw [at_zero H];exact H.apos
  have h₁ : 0<c 0 := by unfold c;rw [at_zero H];exact H.cp
  have h₂ : 0<t 0 := by unfold t;rw [at_zero H];exact ht
  have h₃ : p.pStar<m 0 := by unfold m;rw [at_zero H];exact H.star
  have h₄ : m 0<p.k := by unfold m;rw [at_zero H];exact H.ceiling
  filter_upwards [ha.eventually (Ioi_mem_nhds h₀),hc.eventually (Ioi_mem_nhds h₁),
    htc.eventually (Ioi_mem_nhds h₂),hmc.eventually (Ioi_mem_nhds h₃),hmc.eventually (Iio_mem_nhds h₄)]
      with s hs hc ht hl hu
  exact at_point H x s hs hc ht hl hu

private theorem cancel : ChamberResponse.b p=
    (2*p.C*p.A+p.e)*yA p+p.A*ye p+yj p := by
  have hd := pos H
  have hp := H.apos
  have hq := H.q2
  have hk := H.kpos
  unfold ChamberResponse.b ChamberResponse.ell ChamberResponse.diry yA ye yj
  rw [(values H).2,(values H).1]
  unfold jh ew Params.γ Params.t
  field_simp [hd.ne',hq.ne',mul_comm p.q 2]
  unfold Params.k; ring



def change (p : Params) (x y : ℝ) := ChamberResponse.stationary p y+x*y^2+E p x*y+J p x

private theorem node (hq : 0 < p.q) {v : ℝ} (hv : 0 < v) (h₀ : p.R (-v)=0)
    (h₁ : deriv p.R (-v)=0) (x : ℝ) :
    change p x (-v)=(p.A+v)*(X p+x*(v+eta p)) := by
  let hp : ChamberCollision.Basic p := ⟨H.apos,hq,by linarith only [H.hi]⟩
  have h := ChamberResponse.opposite hp hv h₀ h₁
  have hw : ChamberResponse.w p=0 := by simp only [ChamberResponse.w,H.zero,mul_zero,zero_div]
  rw [hw,zero_mul,add_zero,cancel H] at h
  have hn := (negative H).ne
  unfold change J E
  field_simp
  linear_combination h

theorem stationary (x : ℝ) {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0)
    (hy : g 0=y) (hn : y ≠ 0) (hr : deriv p.R y=0) :
    HasDerivAt (fun s => (curve p x s).R (g s)) (change p x y) 0 := by
  obtain ⟨ha,hc,he,hj⟩ := moving H x
  let U := fun s => (curve p x s).e-p.e
  let V := fun s => (curve p x s).j-p.j
  let T := fun y : ℝ => p.t/y+p.q*p.t^2/y^2
  have hne : g 0 ≠ 0 := hy.trans_ne hn
  have h : (fun s => (curve p x s).R (g s)) =ᶠ[𝓝 0]
      (fun s => p.R (g s)+s*(ChamberResponse.stationary p (g s)+x*(g s)^2)+U s*(g s)+V s+s^2*T (g s)) := by
    filter_upwards [hg.continuousAt.eventually_ne hne] with s hs
    rw [Params.R_expand _ hs,Params.R_expand _ hs]
    unfold ChamberResponse.stationary U V T curve Params.t
    ring
  have hS : DifferentiableAt ℝ (fun y => ChamberResponse.stationary p y+x*y^2) (g 0) := by
    unfold ChamberResponse.stationary
    fun_prop (disch := positivity)
  have hT : DifferentiableAt ℝ T (g 0) := by unfold T;fun_prop (disch := positivity)
  have hR := (Confinement.slope_deriv p hne).differentiableAt.hasDerivAt
  let d := hg.hasDerivAt
  let i := hasDerivAt_id' (0:ℝ)
  let k := (hR.comp 0 d).fun_add (i.fun_mul (hS.hasDerivAt.comp 0 d))
  let l := (k.fun_add ((he.sub_const p.e).fun_mul d)).fun_add (hj.sub_const p.j)
  refine ((l.fun_add ((i.fun_pow 2).fun_mul (hT.hasDerivAt.comp 0 d))).congr_of_eventuallyEq h).congr_deriv ?_
  simp only [Function.comp_apply,hy,hr,at_zero H,change,Nat.cast_ofNat,Nat.reduceSub]
  ring

def Opens (p : Params) (x : ℝ) : Prop :=
  0 < p.q → ∀ v : ℝ, 0 < v → p.R (-v)=0 → deriv p.R (-v)=0 →
    ∀ g : ℝ → ℝ, DifferentiableAt ℝ g 0 → g 0= -v →
      ∃ h : ℝ, 0 < h ∧ HasDerivAt (fun s => (curve p x s).R (g s)) h 0

theorem opens {x : ℝ} (hx : 0 ≤ x) : Opens p x := by
  intro hq v hv h₀ h₁ g hg hy
  refine ⟨change p x (-v),?_,stationary H x hg hy (neg_ne_zero.mpr hv.ne') h₁⟩
  rw [node H hq hv h₀ h₁]
  exact mul_pos (add_pos H.apos hv) (add_pos_of_pos_of_nonneg (xpos H)
    (mul_nonneg hx (add_pos hv (target H).1).le))



/-- The chart deformation restoring the damping root and keeping
    the active residue zero has zero pressure on the cubic wall. -/
theorem balance (V : Bundle p w l u b) :
    IntegrableOn (deltaA p V.f V.g) (Ioi 0) ∧
    yA p*ChamberPhysicalRank.coefficient p V.f V.g+ye p*mean p.q w =
      ((2*p.C*p.A+p.e)*yA p+p.A*ye p)*total p.q w := by
  rcases lt_or_gt_of_ne H.nz with h|h
  · obtain ⟨hA,hM⟩ := ChamberNegativeAction.bundle V H.lo h
    have hc : ChamberNegativeAction.cost p=0 := by simp [ChamberNegativeAction.cost,H.root]
    unfold ChamberNegativeAction.result ChamberNegativeRank.response at hM
    rw [hc,cancel H] at hM
    exact ⟨hA,by linarith only [hM]⟩
  let hp : ChamberCollision.Basic p := ⟨H.apos,h,by linarith only [H.hi]⟩
  obtain ⟨M,m,d,S,hW,hi⟩ := V.integral hp (by linarith only [H.hi])
  have hc : ChamberResponse.w p=0 := by simp [ChamberResponse.w,H.zero]
  obtain ⟨hA,hM⟩ := ChamberPhysicalRank.bundle hp H.large V hW hi
  rw [hc,cancel H,←hW.nrm.2,←hW.ave.2] at hM
  unfold mean total
  exact ⟨hA,by linarith only [hM]⟩

def theory (p : Params) (x : ℝ) (w : ℝ → ℝ) := -X p*one p w+x*two p w
def row (p : Params) (f : Branch) (x y : ℝ) :=
    actionA p f y+r p.q y*f.H y*(x*y^2+E p x*y+J p x)

theorem paired (V : Bundle p w l u b) (x : ℝ) :
    IntegrableOn (row p V.f x) (Ioo l u) ∧ IntegrableOn (row p V.g x) (Ioo l u) ∧
    (∫ y in Ioo l u, row p V.f x y)-(∫ y in Ioo l u, row p V.g x y)=theory p x w := by
  obtain ⟨hF,hG⟩ := ChamberNegativeMass.branches V
  obtain ⟨hA,hB⟩ := balance H V
  have he : IntegrableOn w (Ioo l u) := by rw [←V.same];exact hF.sub hG
  have hw (y : ℝ) (hy : y ∉ Ioo l u) : w y=0 := by
    rw [←congrFun V.same y];exact V.pair.outside hy
  obtain ⟨hm,hv,_⟩ := smooth_moments (q:=p.q) V.lo he hw
  let G (y : ℝ) := r p.q y*(x*y^2+E p x*y+J p x)
  have hg : ContinuousOn G (Icc l u) := by
    intro y hy
    have hr := (dr (q:=p.q) (V.lo.trans_le hy.1)).continuousAt
    unfold G
    apply ContinuousAt.continuousWithinAt;fun_prop
  obtain ⟨hf,hk⟩ := ChamberTimeIntegral.pair V (by linarith only [H.lo]) ChamberTimeIntegral.aDir
  have hj (f : Branch) (hh : IntegrableOn f.H (Ioo l u))
      (h₀ : IntegrableOn (ChamberTimeIntegral.row p f ChamberTimeIntegral.aDir) (Ioo l u)) :
      IntegrableOn (row p f x) (Ioo l u) := by
    have h₁ := hh.continuousOn_mul_of_subset hg isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
    refine IntegrableOn.congr_fun (h₀.add h₁) ?_ measurableSet_Ioo
    intro y hy
    unfold row G ChamberTimeIntegral.row ChamberTimeIntegral.aDir
    simp only [Pi.add_apply]
    ring
  have hi₁ := hj _ hF hf
  have hi₂ := hj _ hG hk
  refine ⟨hi₁,hi₂,?_⟩
  let a := ye p/yA p
  let c := -(2*p.C*p.A+p.e)-p.A*a
  let d := test p w (fun _ => 1)
  let j := test p w (fun y => y-eta p)
  let D (y : ℝ) := deltaA p V.f V.g y+a*ChamberLoopBarrier.first p.q w y+c*mass p.q w y+(-X p)*d y+x*j y
  have heq (y : ℝ) : row p V.f x y-row p V.g x y=D y := by
    unfold row D d j test density J E a c deltaA ChamberLoopBarrier.first mass
    rw [←congrFun V.same y]
    unfold ChamberPressure.E;ring
  rw [←integral_sub hi₁ hi₂]
  simp_rw [heq]
  have hn (y : ℝ) (hy : y ∈ Ioi 0 \ Ioo l u) : D y=0 := by
    rw [←heq]
    simp [row,actionA,V.rise.outside _ hy.2,V.fall.outside _ hy.2]
  rw [←setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Ioo l u ⊆ Ioi 0 from fun _ h => V.lo.trans h.1) hn]
  have h₁ : IntegrableOn d (Ioi 0) := integrable V (fun _ _ => continuousAt_const)
  have h₂ : IntegrableOn j (Ioi 0) := integrable V (fun _ _ => continuousAt_id.sub continuousAt_const)
  have h₃ : IntegrableOn (fun y => deltaA p V.f V.g y+a*ChamberLoopBarrier.first p.q w y) (Ioi 0) :=
    hA.add (hv.const_mul a)
  have h₄ : IntegrableOn (fun y => deltaA p V.f V.g y+a*ChamberLoopBarrier.first p.q w y+c*mass p.q w y) (Ioi 0) :=
    h₃.add (hm.const_mul c)
  have h₅ : IntegrableOn (fun y => deltaA p V.f V.g y+a*ChamberLoopBarrier.first p.q w y+c*mass p.q w y+(-X p)*d y) (Ioi 0) :=
    h₄.add (h₁.const_mul _)
  unfold D
  rw [integral_add h₅ (h₂.const_mul _),integral_add h₄ (h₁.const_mul _),
    integral_add h₃ (hm.const_mul _),integral_add hA (hv.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul]
  change ChamberPhysicalRank.coefficient p V.f V.g+a*mean p.q w+c*total p.q w+
    (-X p)*one p w+x*two p w=theory p x w
  have hu := (negative H).ne
  unfold theory c a
  field_simp
  linear_combination hB



open ChamberTimeIntegral (Arc det trace)
open ChamberRight (Homoclinic)

def fieldDir (p : Params) (x : ℝ) (z : Plane) : Plane :=
  (-z.1+x*z.2^2+E p x*z.2+J p x,p.t)

theorem field (x : ℝ) (z : Plane) :
    HasDerivAt (fun s => (curve p x s).field.eval z) (fieldDir p x z) 0 := by
  obtain ⟨ha,hc,he,hj⟩ := moving H x
  have hr : (fun s => (curve p x s).field.eval z) =
      fun s => (p.q*z.1^2+(1-(curve p x s).A+z.2)*z.1+(curve p x s).C*z.2^2+
                      (curve p x s).e*z.2+(curve p x s).j,z.1*z.2+(curve p x s).A*p.t) := by
    funext s
    rw [Params.field_eval]
    rfl
  rw [hr]
  let h := (((ha.const_sub 1).add_const z.2).mul_const z.1).const_add (p.q*z.1^2)
  let k := ((h.fun_add (hc.mul_const (z.2^2))).fun_add (he.mul_const z.2)).fun_add hj
  let m := (ha.mul_const p.t).const_add (z.1*z.2)
  refine (k.prodMk m).congr_deriv ?_
  unfold fieldDir;ext <;> dsimp <;>ring

omit H
def timed (p : Params) (z : ℝ → Plane) (x t : ℝ) :=
  trace p z 0 t*det (fieldDir p x (z t)) (p.field.eval (z t))

private theorem reflect {x : ℝ} {z : ℝ → Plane} {s : Set ℝ} {k j : ℝ} {f : Branch}
    (h : Arc p f z 0 k j l u s) (hz : p.field.Solution z)
    (hl : 0 < l) (hk : 0 < k) (hj : j ≠ 0) (hf : IntegrableOn (row p f x) (Ioo l u)) :
    IntegrableOn (timed p z x) s ∧
      (∫ y in Ioo l u, row p f x y)=j*k*(∫ t in s, timed p z x t) := by
  let Y := fun t => (z t).2
  let V := fun t => (p.field.eval (z t)).2
  have hd : ∀ t ∈ s, HasDerivWithinAt Y (V t) s t := fun t _ => (show HasDerivAt Y (V t) t from (hz t).snd).hasDerivWithinAt
  have hs : Y '' s=Ioo l u := h.image
  have hc : EqOn (fun t => |V t| • row p f x (Y t)) (fun t => j*k*timed p z x t) s := by
    intro t ht
    have hy : (z t).2 ∈ Ioo l u := hs ▸ mem_image_of_mem _ ht
    let e : Column := ⟨1,E p x,J p x+x*(z t).2^2⟩
    have h₁ := ChamberTimeIntegral.along (h.reads _ ht) (hl.trans hy.1) (h.nz _ ht) e
    have h₂ : ChamberTimeIntegral.row p f e (z t).2=row p f x (z t).2 := by
      unfold ChamberTimeIntegral.row e row;ring
    have h₃ : ChamberTimeIntegral.clock p z 0 e t=timed p z x t := by
      unfold ChamberTimeIntegral.clock ChamberTimeIntegral.perturb timed fieldDir e det
      ring
    rw [h₂,h₃] at h₁
    simp only [V,Y,smul_eq_mul,h.sign _ ht,mul_assoc,h₁]
  have hm := (integrableOn_image_iff_integrableOn_abs_deriv_smul h.measurable hd h.inj (row p f x)).mp
    (by rwa [hs])
  have hi := hm.congr_fun hc h.measurable
  constructor
  · have he := hi.div_const (j*k)
    simpa only [mul_div_cancel_left₀ _ (mul_ne_zero hj hk.ne')] using! he
  rw [←hs,integral_image_eq_integral_abs_deriv_smul h.measurable hd h.inj,setIntegral_congr_fun h.measurable hc,
    integral_const_mul]

include H
theorem loop (c : Homoclinic p) (x : ℝ) :
    Integrable (timed p c.z x) ∧ ∃ k > (0:ℝ),
      k*(∫ t, timed p c.z x t)=theory p x (ChamberMassBridge.signed c H.range) := by
  let B := pack H c
  obtain ⟨hf,hg,hd⟩ := paired H B x
  obtain ⟨k,hk,hi,ho⟩ := ChamberTimeIntegral.homoclinic_solo H.range B
  obtain ⟨ha,hr⟩ := reflect hi c.ode B.lo hk (by norm_num) hf
  obtain ⟨hb,hs⟩ := reflect ho c.ode B.lo hk (by norm_num) hg
  rw [hr,hs] at hd
  have hh : IntegrableOn (timed p c.z x) (Ici 0) := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr ha
  have h : Integrable (timed p c.z x) := by
    rw [←integrableOn_univ,←Iio_union_Ici (a := (0:ℝ))]
    exact integrableOn_union.mpr ⟨hb,hh⟩
  refine ⟨h,k,hk,?_⟩
  rw [←integral_add_compl (s := Ici 0) measurableSet_Ici h,compl_Ici,integral_Ici_eq_integral_Ioi]
  linarith only [hd]



def bound (p : Params) := X p*(8*(1+scale p))/ChamberSecant.margin p.p p.q

def Good (p : Params) (c : Homoclinic p) (x : ℝ) : Prop :=
    0 < x ∧ x < bound p ∧ curve p x 0=p ∧
      (∀ᶠ s in 𝓝 0, Wall (curve p x s)) ∧
      (∀ z, HasDerivAt (fun s => (curve p x s).field.eval z) (fieldDir p x z) 0) ∧
      Opens p x ∧ Integrable (timed p c.z x) ∧ (∫ t, timed p c.z x t)<0

/-- Simultaneous strict descent and opening of an opposite birth
    for one actual weak loop, with an explicit upper velocity bound. -/
theorem physical (c : Homoclinic p) : ∃ x : ℝ, Good p c x := by
  obtain ⟨_,_,a₁,a₂,h₁,h₂,ha,hb,h⟩ := ChamberWeakWall.physical H c
  let x := X p*a₂/a₁
  have hx := xpos H
  have hm := ChamberSecant.margin_pos H.shape
  have hd := mul_pos hx h₂
  have hu : 0 < x := div_pos hd h₁
  have ht : x<bound p :=
    (div_le_div_of_nonneg_left hd.le hm ha).trans_lt
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hb hx) hm)
  obtain ⟨hK,k,hk,he⟩ := loop H c x
  refine ⟨x,hu,ht,at_zero H x,retains H x,field H x,opens H hu.le,hK,?_⟩
  apply neg_of_mul_neg_right _ hk.le
  rw [he]
  have heq : theory p x (ChamberMassBridge.signed c H.range)= -(X p/a₁)*
      (a₁*one p (ChamberMassBridge.signed c H.range)-a₂*two p (ChamberMassBridge.signed c H.range)) := by
    unfold theory x
    field_simp;ring
  rw [heq]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hx h₁)) h

#print axioms physical



/-- Directional derivative with a varying state in the same
    nonlinear parameter path. -/
private theorem family_rate {x : ℝ} {f : ℝ → Plane} {v : Plane}
    (hf : HasDerivAt f v 0) :
    HasDerivAt (fun s => (curve p x s).field.eval (f s))
      (Retention.jac p.field (f 0) v+fieldDir p x (f 0)) 0 := by
  obtain ⟨ha,hc,he,hj⟩ := moving H x
  have hq : (fun s => (curve p x s).field.eval (f s))=fun s => p.field.eval (f s)+
      (s*(-(f s).1+x*(f s).2^2)+((curve p x s).e-p.e)*(f s).2+((curve p x s).j-p.j),s*p.t) := by
    funext s
    rw [Params.field_eval,Params.field_eval]
    unfold curve Params.t
    ext <;> dsimp <;>ring
  rw [hq]
  let a := hasDerivAt_id' (0:ℝ)
  have hf₁ : HasDerivAt (fun s => (f s).1) v.1 0 := hf.fst
  have hf₂ : HasDerivAt (fun s => (f s).2) v.2 0 := hf.snd
  let b := a.fun_mul (hf₁.neg.fun_add ((hf₂.fun_pow 2).const_mul x))
  let c := (b.fun_add ((he.sub_const p.e).fun_mul hf₂)).fun_add (hj.sub_const p.j)
  refine ((Retention.field_rate p.field hf).fun_add (c.prodMk (a.mul_const p.t))).congr_deriv ?_
  simp only [at_zero H,one_mul,sub_self,zero_mul,add_zero,fieldDir]
  rfl

omit H
variable {x t : ℝ} {z η : ℝ → Plane} {c : Homoclinic p}
open ChamberEndpointVariation (prim Bounded)
def Vary (p : Params) (z η : ℝ → Plane) (x t : ℝ) :=
  HasDerivAt η (Retention.jac p.field (z t) (η t)+fieldDir p x (z t)) t

private theorem primitive (hz : p.field.Solution z) (hv : Vary p z η x t) :
    HasDerivAt (prim p z η 0) (timed p z x t) t := by
  let e : Column := ⟨1,E p x,J p x+x*(z t).2^2⟩
  have he : ChamberTimeIntegral.perturb p e (z t)=fieldDir p x (z t) := by
    unfold ChamberTimeIntegral.perturb e fieldDir
    ext <;> dsimp <;> ring
  have hn : ChamberEndpointVariation.Vary p z η e t := by
    unfold ChamberEndpointVariation.Vary;rw [he];exact hv
  have hd := ChamberEndpointVariation.primitive hz hn 0
  unfold ChamberTimeIntegral.clock at hd
  rw [he] at hd
  exact hd

structure Family (p : Params) (z : ℝ → Plane) (x : ℝ) (S : Set ℝ) where
  f : Plane → Plane
  same : ∀ t ∈ S, f (0,t)=z t
  smooth : ∀ t ∈ S, ContDiffAt ℝ 2 f (0,t)
  ode : ∀ t ∈ S, ∀ᶠ w in 𝓝 ((0,t):Plane),
    HasDerivAt (fun s => f (w.1,s)) ((curve p x w.1).field.eval (f w)) w.2

namespace Family
variable {S : Set ℝ} (g : Family p z x S)
def column (t : ℝ) := fderiv ℝ g.f (0,t) (1,0)

-- The mixed-partial and section arguments below follow ChamberEndpointVariation.

private theorem mixed {f : Plane → Plane} {w : Plane} {ψ : ℝ → Plane} {t : ℝ} {u v : Plane}
    (hs : ContDiffAt ℝ 2 f w) (dψ : HasDerivAt ψ u t) (e : ψ t = w) :
    HasDerivAt (fun s => fderiv ℝ f (ψ s) v) (fderiv ℝ (fderiv ℝ f) w u v) t := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) w := hs.fderiv_right (by norm_num)
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq t dψ e.symm
  simpa only [Function.comp_apply,map_zero,add_zero] using hd.clm_apply (hasDerivAt_const t v)

theorem variation (H : Wall p) (t : ℝ) (ht : t ∈ S) : Vary p z g.column x t := by
  have hc := g.smooth t ht
  have hs : IsSymmSndFDerivAt ℝ g.f (0,t) := hc.isSymmSndFDerivAt (by simp)
  have h₁ := (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) t)
  have h₂ := (hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t)
  have hm := mixed (v := (1,0)) hc h₂ rfl
  have hn := mixed (v := (0,1)) hc h₁ rfl
  have heq : ∀ᶠ u in 𝓝 (0:ℝ), fderiv ℝ g.f (u,t) (0,1) =
      (curve p x u).field.eval (g.f (u,t)) := by
    filter_upwards [h₁.continuousAt.eventually (g.ode t ht),
      h₁.continuousAt.eventually (hc.eventually (by simp))] with u hu hd
    have hx := (hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))
    exact hx.unique hu
  have hf := (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0:ℝ) h₁
  have hv := family_rate H (x:=x) hf
  have hr := hn.unique (hv.congr_of_eventuallyEq heq)
  simp only [Function.comp_apply,id_eq,g.same t ht] at hr
  rw [hs (0,1) (1,0),hr] at hm
  exact hm

def height (s : ℝ → ℝ) (u : ℝ) := (g.f (u,s u)).2

theorem endpoint (H : Wall p) {s : ℝ → ℝ} (ht : t ∈ S) (hs : s 0=t) (hd : DifferentiableAt ℝ s 0)
    (hz : (p.field.eval (z t)).2=0) : HasDerivAt (g.height s) (g.column t).2 0 := by
  have h := ((g.smooth t ht).differentiableAt (by norm_num)).hasFDerivAt
  have hv := h.comp_hasDerivAt t ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t))
  have he : fderiv ℝ g.f (0,t) (0,1)=p.field.eval (z t) := by
    have hh := hv.unique (g.ode t ht).self_of_nhds
    simpa only [at_zero H,zero_smul,add_zero,g.same t ht] using hh
  have hk := h.comp_hasDerivAt_of_eq (0:ℝ) ((hasDerivAt_id (0:ℝ)).prodMk hd.hasDerivAt)
    (show ((0,t):Plane)=(0,s 0) by rw [hs])
  rw [show (1,deriv s 0) = ((1,0):Plane) + deriv s 0 • ((0,1):Plane) by simp,
    map_add,map_smul,he] at hk
  have hh : HasDerivAt (g.height s) ((g.column t).2 + deriv s 0 * (p.field.eval (z t)).2) 0 := hk.snd
  rwa [hz,mul_zero,add_zero] at hh

structure Hit (b : ℝ) where
  time : ℝ → ℝ
  base : time 0=b
  smooth : DifferentiableAt ℝ time 0
  section_eq : ∀ᶠ s in 𝓝 0, (g.f (s,time s)).1=(z b).1
  unique_at : ∀ᶠ w in 𝓝 ((0,b):Plane), (g.f w).1=(z b).1 ↔ time w.1=w.2

theorem crosses (H : Wall p) (ht : t ∈ S) (hv : (p.field.eval (z t)).1 ≠ 0) : Nonempty (g.Hit t) := by
  let f := fun w => (g.f w).1
  have hf : ContDiffAt ℝ 1 f (0,t) := (g.smooth t ht).fst.of_le (by norm_num)
  have dz : HasDerivAt (fun s => g.f (0,s)) (p.field.eval (z t)) t := by
    simpa only [at_zero H,g.same t ht,zero_smul,add_zero] using (g.ode t ht).self_of_nhds
  have hh : fderiv ℝ f (0,t) (0,1) ≠ 0 := by
    have hd := (hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t))
    have he : HasDerivAt (fun s => f (0,s)) (p.field.eval (z t)).1 t := dz.fst
    rwa [hd.unique he]
  have hi : ((fderiv ℝ f (0,t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hh),?_⟩
    ext
    simp
  have he : f (0,t)=(z t).1 := congrArg Prod.fst (g.same t ht)
  refine ⟨⟨hf.implicitFunction one_ne_zero hi,hf.implicitFunction_apply_self one_ne_zero hi,
    (hf.contDiffAt_implicitFunction one_ne_zero hi).differentiableAt one_ne_zero,?_,?_⟩⟩
  · rw [←he]; exact hf.eventually_apply_implicitFunction one_ne_zero hi
  rw [←he]; exact hf.eventually_apply_eq_iff_implicitFunction one_ne_zero hi
end Family


def rate (c : Homoclinic p) (x : ℝ) := (∫ t, timed p c.z x t)/p.R (p.A-c.M)
def Splits (c : Homoclinic p) (x : ℝ) : Prop :=
  ∀ (f : Family p c.z x (Ici 0)) (g : Family p c.z x (Iic 0)),
    Bounded f.column atTop → Bounded g.column atBot →
    Nonempty (f.Hit 0) ∧ Nonempty (g.Hit 0) ∧ ∀ (i : f.Hit 0) (o : g.Hit 0),
    HasDerivAt (fun s => f.height i.time s - g.height o.time s) (rate c x) 0

include H
theorem splits (c : Homoclinic p) (x : ℝ) : Splits c x := by
  let B := pack H c
  have hz : (p.field.eval (c.z 0)).1 ≠ 0 := by
    rw [c.turn,p.field_nullcline B.lo.ne']
    exact (ChamberLoopGeometry.bottom c).ne'
  have hz' : (p.field.eval (c.z 0)).2=0 := by rw [c.turn,p.field_nullcline B.lo.ne']
  have hi := (loop H c x).1
  obtain ⟨h₁,h₂⟩ := ChamberEndpointVariation.terminal H.range B
  intro f g hf hg
  refine ⟨f.crosses H (mem_Ici.mpr le_rfl) hz, g.crosses H (mem_Iic.mpr le_rfl) hz,?_⟩
  have hs := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht => primitive c.ode (f.variation H t ht)) hi.integrableOn (h₁.ends hf)
  have hu := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun t ht => primitive c.ode (g.variation H t ht)) hi.integrableOn (h₂.ends hg)
  have he := integral_add_compl (measurableSet_Iic (a := (0:ℝ))) hi
  rw [compl_Iic,hu,hs] at he
  have hv : rate c x=(f.column 0).2-(g.column 0).2 := by
    unfold rate
    rw [←he,ChamberEndpointVariation.prim,ChamberEndpointVariation.prim,c.turn,
      p.field_nullcline B.lo.ne',div_eq_iff (ChamberLoopGeometry.bottom c).ne']
    simp only [trace,intervalIntegral.integral_same,Real.exp_zero,one_mul,det]
    ring
  intro i o
  rw [hv]
  exact (f.endpoint H (mem_Ici.mpr le_rfl) i.base i.smooth hz').sub
    (g.endpoint H (mem_Iic.mpr le_rfl) o.base o.smooth hz')

/-- The splitting derivative on the two weak equalities is
    strictly negative, for both leading-index signs. The
    horizontal double-root value derivative is strictly positive
    on the opposite side at positive q. -/
theorem variation (c : Homoclinic p) :
    ∃ x : ℝ, Good p c x ∧ rate c x<0 ∧ Splits c x := by
  obtain ⟨x,hx⟩ := physical H c
  exact ⟨x,hx,div_neg_of_neg_of_pos hx.2.2.2.2.2.2.2 (ChamberLoopGeometry.bottom c),splits H c x⟩

#print axioms variation



/-- Only the coefficients and a nonconstant global solution
    tending to an upper equilibrium in both directions are
    supplied. Neither projection assumptions nor an orbit
    around the weak mark are needed. -/
theorem path (a : ChamberHomoclinic.Path p b) :
    ∃ (c : Homoclinic p) (t x : ℝ), p.A+c.h=b ∧ c.z=(fun s => a.z (s+t)) ∧
      Good p c x ∧ rate c x<0 ∧ Splits c x := by
  obtain ⟨c,t,ha,hb,_⟩ := a.retime (region H a)
  obtain ⟨x,hx⟩ := variation H c
  exact ⟨c,t,x,ha,hb,hx⟩

#print axioms path


end
end ChamberWeakPath
