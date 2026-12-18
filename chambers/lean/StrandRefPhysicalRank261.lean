/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberPhysicalRank.lean from the manuscript archive.
   Only imports have been renamed. -/
/- The three rows in the physical A,e,j parameters. -/
import StrandRefResponse261
import StrandRefHomoclinic261

noncomputable section
open FourCycles ChamberAscent ChamberPressure ChamberBranches ChamberResponse
open Set MeasureTheory
namespace ChamberPhysicalRank
variable {p : Params} {y l h n v : ℝ} {V : ℝ → ℝ}

/-- A determinant row in the normalized coefficient chart. -/
def coefficient (p : Params) (f g : Branch) :=
  ∫ y in Ioi 0, deltaA p f g y

theorem bundle (hp : ChamberCollision.Basic p) (hA : 1 < p.A)
    (k : Bundle p V l h n) {M m d S : ℝ} (W : Row p.q p.A V M m d S)
    (G : Identity p.q p.A p.α p.β p.θ M m d S) :
    IntegrableOn (deltaA p k.f k.g) (Ioi 0) ∧
    yA p*coefficient p k.f k.g+ye p*m+yj p*M=b p*M+w p*S := by
  obtain ⟨r,hr,hs⟩ := k.start
  have hl := k.lo
  have ha := k.sectionL
  have hu := k.sectionU
  have hi : IntegrableOn k.f.H (Ioo l h) := by
    apply Branch.integrable hl ha hu k.rise ⟨r,hr⟩
    rcases k.stop with ⟨q,hq,_⟩|hq
    · exact Or.inl ⟨q,hq⟩
    exact Or.inr ⟨hq.2.1,hq.2.2.2.1⟩
  have ho : IntegrableOn k.g.H (Ioo l h) := by
    apply Branch.integrable hl ha hu k.fall ⟨r,hs⟩
    rcases k.stop with ⟨q,_,hq⟩|hq
    · exact Or.inl ⟨q,hq⟩
    exact Or.inr ⟨hq.2.2.1,hq.2.2.2.2⟩
  have hd : End p k.f k.g l h h := k.stop.imp_right (fun h => ⟨h.2.1,h.2.2.1⟩)
  exact normalized hp hA hl ha hu k.rise k.fall (Or.inl k.start) hd
    (fun y h => (k.signs y h).2.2.1.ne') (fun y h => (k.signs y h).2.2.2.ne')
    hi ho (by rw [k.same]; exact W) G

/-- Determinant with rows D,L,N and columns A,e,j. -/
def jac (i o n μ m v : ℝ) := (i-n)*(m+v)-(o-n)*(μ+v)

def crossing (i o n μ m v : ℝ) : Prop :=
  jac i o n μ m v < 0 ∧
  ∃ s : ℝ, 0 < s ∧ ∀ z : ℝ, |z| < s → ∃ e j : ℝ,
    i+e*μ+j=0 ∧ 0 < o+e*m+j ∧ n-e*v+j=z

theorem unfold_crossing {i o n μ m v : ℝ} (hm : 0 < μ+v)
    (hj : jac i o n μ m v < 0) : crossing i o n μ m v := by
  refine ⟨hj,?_⟩
  let e (z : ℝ) := (n-i-z)/(μ+v)
  let j (z : ℝ) := -i-e z*μ
  have h (z : ℝ) : i+e z*μ+j z=0 ∧ n-e z*v+j z=z := by
    unfold j e; constructor <;> field_simp <;> ring
  have hp : 0 < o+e 0*m+j 0 := by
    have he : o+e 0*m+j 0= -jac i o n μ m v/(μ+v) := by
      unfold jac j e; field_simp;ring
    rw [he]
    exact div_pos (neg_pos.mpr hj) hm
  have hc : ContinuousAt (fun z => o+e z*m+j z) 0 := by unfold j e;fun_prop
  obtain ⟨s,hs,hpos⟩ := Metric.eventually_nhds_iff.mp (continuousAt_const.eventually_lt hc hp)
  refine ⟨s,hs,fun z hz => ⟨e z,j z,(h z).1,hpos ?_,(h z).2⟩⟩
  simpa using hz


variable {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} {c : ChamberRight.Homoclinic p}

def Physical (u : ChamberLoopGeometry.Data Γ c) (ha : p.admissible) (hC : 0 < p.C)
    (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1) (v : ℝ) : Prop :=
  ∃ i : Normalize.Reads p v u.orbit, ∃ o : Normalize.Reads p v u.loop,
    let d := orbit u hr hn i.pos
    let k := positive_loop u ha hC o.pos
    0 < i.m ∧ IntegrableOn (deltaA p d.f d.g) (Ioi 0) ∧
      IntegrableOn (deltaA p k.f k.g) (Ioi 0) ∧
      crossing (coefficient p d.f d.g) (coefficient p k.f k.g)
        (stationary p (-v)) i.m o.m v

theorem from_complete (u : ChamberLoopGeometry.Data Γ c) (hp : p.indefinite)
    (ha : p.admissible) (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1)
    (hw : ChamberAscent.Wall p.q p.A p.α p.β p.θ v)
    (hv : 0 < v) (h₀ : p.R (-v)=0) (h₁ : deriv p.R (-v)=0)
    (H : Normalize.Complete u v) : Physical u ha hp.2.1 hr hn v := by
  have hb := ChamberCollision.Basic.of_indefinite hp
  have hA := hw.A2
  have hA' : 1 < p.A := by linarith
  have hY := ascending hA hw.q1
  have hw' : 0 < w p := by
    have := hw.a0
    have := hp.1
    unfold w
    positivity
  obtain ⟨i,o,hi,hd⟩ := H
  let d := orbit u hr hn i.pos
  let k := positive_loop u ha hp.2.1 o.pos
  have hi' := bundle hb hA' d i.row i.moment
  have ho' := bundle hb hA' k o.row o.moment
  have hp' := opposite hb hv h₀ h₁
  have hz := (hd (b p) (w p) hw').1
  refine ⟨i,o,hi,hi'.1,ho'.1,unfold_crossing (add_pos hi hv) ?_⟩
  simp only [mul_one] at hi' ho'
  rw [←hi'.2,←ho'.2,←hp'] at hz
  have he : -yA p*jac (coefficient p d.f d.g) (coefficient p k.f k.g)
      (stationary p (-v)) i.m o.m v < 0 := by
    unfold jac
    unfold ChamberAscent.det at hz
    linarith only [hz]
  exact neg_of_mul_neg_right he (neg_pos.mpr hY).le

theorem physical (hp : p.indefinite) {z : Plane}
    (heq : p.field.eval z=0) (hsink : p.field.trace z<0) (hy : 0 < z.2)
    (hsur : Surrounds Γ z) (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1)
    (c : ChamberRight.Homoclinic p) (hc : ∀ x ∈ Γ, x.2 ∈ Ioo (p.A-c.M) (p.A+c.h))
    (hv : 0 < v) (hr₀ : p.R (-v)=0) (hr₁ : deriv p.R (-v)=0) :
    ∃ ha : p.admissible, ∃ u : ChamberLoopGeometry.Data Γ c, Physical u ha hp.2.1 hr hn v := by
  have hm : p.field.attractingFocus z := by
    obtain ⟨y,hy',hmv,⟨T,hT,hper⟩,hg⟩ := hr.periodic
    let L : Loop p.field := ⟨y,hy',hmv,T,hT,hper⟩
    exact ⟨enclosed_good (L:=L) (hg.symm ▸ hsur) heq,hsink⟩
  have hΓ := ChamberCollision.sink_cycle (Confinement.horiz p) hm hsur hr.periodic
  have ha := (ChamberHigh.indefinite_sink hp hm hy hΓ hr hn.le).1
  obtain ⟨u,hu⟩ := Normalize.collision hp heq hsink hy hsur hr hn c hc hv hr₀ hr₁
  have hw := ChamberAscentBridge.of_return hp heq hsink hy hsur hr hn.le hv hr₀ hr₁
  exact ⟨ha,u,from_complete u hp ha hr hn hw hv hr₀ hr₁ hu⟩

def segment (p : Params) (t j s : ℝ) := line p (-yA p) (t-ye p) (j-yj p) s
def score (p : Params) (t j s : ℝ) :=
  let u := segment p t j s
  ChamberCoercive.R p.q u.A u.α u.β p.θ
def decreasing (p : Params) (t j : ℝ) : Prop :=
  deriv (score p t j) 0 < 0 ∧
  ∀ B τ, ChamberCoercive.Higher p.q p.A p.θ B →
    ChamberCoercive.R p.q p.A p.α p.β p.θ ≤ B → τ ≤ ChamberCoercive.time p.q p.θ B →
    deriv (fun s => (segment p t j s).A^τ*score p t j s) 0 < 0

theorem step (hp : ChamberCollision.Basic p) : -yA p=ChamberCoercive.step p.q p.A := by
  have := hp.apos
  unfold yA ChamberCoercive.step ChamberCoercive.X ChamberCoercive.k Params.k
  field_simp;ring

open Filter
open scoped Topology

theorem gradient (hp : ChamberCollision.Basic p) (t j : ℝ) :
    HasDerivAt (fun s => (segment p t j s).A) (ChamberCoercive.step p.q p.A) 0 ∧
    HasDerivAt (fun s => (segment p t j s).α+(segment p t j s).β)
      ((p.α+p.β)/(1+p.A)+p.k*p.θ-t) 0 := by
  let Z := p.C+(1+p.q)*p.t^2
  let i := hasDerivAt_id' (0:ℝ)
  have hA := hp.apos
  have hq := hp.qpos
  have hk := sub_pos.mpr hp.qhi
  have hn : 1+2*p.q ≠ 0 := by positivity
  have ha : HasDerivAt (fun s => (segment p t j s).A) (-yA p) 0 :=
    ((i.mul_const (-yA p)).const_add p.A).congr_deriv (one_mul _)
  have he : HasDerivAt (fun s => (segment p t j s).e) (t-ye p) 0 :=
    ((i.mul_const (t-ye p)).const_add p.e).congr_deriv (one_mul _)
  have h₀ : segment p t j 0=p := by simp [segment,line]
  have h : (fun s => (segment p t j s).α+(segment p t j s).β) =ᶠ[𝓝 0]
      (fun s => Z*(1-(segment p t j s).A)-(segment p t j s).e) := by
    have hpos : 0 < (segment p t j 0).A := by rwa [h₀]
    filter_upwards [continuousAt_const.eventually_lt ha.continuousAt hpos] with s hs
    have hx := (segment p t j s).interpolate_e hs hn
    change _=Z*(1-(segment p t j s).A)-_-_ at hx
    linarith only [hx]
  refine ⟨ha.congr_deriv (step hp),?_⟩
  have hd := (((ha.const_sub 1).const_mul Z).fun_sub he).congr_of_eventuallyEq h
  refine hd.congr_deriv ?_
  unfold Z yA ye
  rw [p.interpolate_e hA hn]
  unfold Params.θ Params.k Params.t
  field_simp;ring

theorem actual_decrease (hp : ChamberCollision.Basic p) {t : ℝ}
    (hr : ChamberBranchBridge.Maintains p t) (j : ℝ) :
    decreasing p (ChamberBranchBridge.freq p t) j := by
  let u := ChamberBranchBridge.freq p t
  let F := segment p u j
  let a (s : ℝ) := (F s).A
  let K (s : ℝ) := (F s).α+(F s).β
  have he : F 0=p := by simp [F,segment,line]
  have hs : score p u j = fun s => ChamberCoercive.R p.q (a s) (K s) 0 p.θ := by
    funext s; simp only [score,a,K,F,ChamberCoercive.R,add_zero]
  obtain ⟨h₀,h₁⟩ := gradient hp u j
  have hg := hr a K 0 (by unfold a;rw [he]) (by unfold K; rw [he]) h₀ h₁
  change decreasing p u j
  unfold decreasing
  rw [hs]
  exact hg


def retains (p : Params) (a b μ m t j : ℝ) : Prop :=
  -yA p*a+(t-ye p)*μ+(j-yj p)=0 ∧ 0 < -yA p*b+(t-ye p)*m+(j-yj p)

def Free (u : ChamberLoopGeometry.Data Γ c) (ha : p.admissible) (hC : 0 < p.C)
    (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1) : Prop :=
  0 < -yA p ∧
  ∃ i : ChamberBranchBridge.Unit p u.orbit, ∃ o : ChamberBranchBridge.Unit p u.loop,
    let d := orbit u hr hn i.pos
    let k := positive_loop u ha hC o.pos
    let a := coefficient p d.f d.g
    let b := coefficient p k.f k.g
    IntegrableOn (deltaA p d.f d.g) (Ioi 0) ∧
    IntegrableOn (deltaA p k.f k.g) (Ioi 0) ∧
    (∃ t j, retains p a b i.m o.m t j) ∧
    (ChamberCoercive.Large p.q p.A → ∃ t j, retains p a b i.m o.m t j ∧ decreasing p t j)

theorem unrestricted (hp : p.indefinite) (ha : p.admissible)
    (u : ChamberLoopGeometry.Data Γ c) (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1)
    (H : ChamberBranchBridge.Result u) : Free u ha hp.2.1 hr hn := by
  have hb := ChamberCollision.Basic.of_indefinite hp
  have hA : 1 < p.A := by linarith only [p.A_gt ha]
  have hw : 0 < w p := by
    have := ha.2.2.1
    have := hp.1
    unfold w; positivity
  obtain ⟨hS,i,o,_,hd,hL⟩ := H
  let d := orbit u hr hn i.pos
  let k := positive_loop u ha hp.2.1 o.pos
  have hi := bundle hb hA d i.row i.moment
  have ho := bundle hb hA k o.row o.moment
  have hr' {t j : ℝ}
      (h₁ : -(b p+w p*i.S)+t*i.m+j=0) (h₂ : 0 < -(b p+w p*o.S)+t*o.m+j) :
      retains p (coefficient p d.f d.g) (coefficient p k.f k.g) i.m o.m t j := by
    unfold retains
    constructor
    · linarith only [hi.2,h₁]
    linarith only [ho.2,h₂]
  rw [←step hb] at hS
  refine ⟨hS,i,o,hi.1,ho.1,?_,?_⟩
  · obtain ⟨t,j,h₁,h₂⟩ := hd (b p) (w p) hw
    exact ⟨t,j,hr' h₁ h₂⟩
  intro h
  obtain ⟨_,t,_,_,hm,ht⟩ := hL h
  obtain ⟨j,h₁,h₂⟩ := hm (b p)
  have he : ChamberBranchBridge.amp p=w p := by
    unfold ChamberBranchBridge.amp ChamberBranchBridge.factor w;ring
  rw [he] at h₁ h₂
  exact ⟨_,j,hr' h₁ h₂,actual_decrease hb ht j⟩

/-- A neutral return and a nonconstant homoclinic trajectory
    enforce both the ordinary ascent and the constrained Jacobian
    sign, for the physical adjoint integrals. -/
theorem path (hp : p.indefinite) {z : Plane}
    (heq : p.field.eval z=0) (hsink : p.field.trace z<0) (hy : 0 < z.2)
    (hsur : Surrounds Γ z) (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1)
    (a : ChamberHomoclinic.Path p h) :
    ∃ ha : p.admissible, ∃ c : ChamberRight.Homoclinic p, ∃ u : ChamberLoopGeometry.Data Γ c,
      p.A+c.h=h ∧ (∃ t : ℝ, c.z=fun s => a.z (s+t)) ∧
      Free u ha hp.2.1 hr hn ∧
      ∀ v : ℝ, 0 < v → p.R (-v)=0 → deriv p.R (-v)=0 → Physical u ha hp.2.1 hr hn v := by
  have hm : p.field.attractingFocus z := by
    obtain ⟨y,hy',hmv,⟨T,hT,hper⟩,hg⟩ := hr.periodic
    let L : Loop p.field := ⟨y,hy',hmv,T,hT,hper⟩
    exact ⟨enclosed_good (L:=L) (hg.symm ▸ hsur) heq,hsink⟩
  have hΓ := ChamberCollision.sink_cycle (Confinement.horiz p) hm hsur hr.periodic
  have ha := (ChamberHigh.indefinite_sink hp hm hy hΓ hr hn.le).1
  obtain ⟨c,u,hc,ht,_,_,hF,hR⟩ := ChamberHomoclinic.physical hp heq hsink hy hsur hr hn a
  refine ⟨ha,c,u,hc,ht,unrestricted hp ha u hr hn hF,?_⟩
  intro v hv h₀ h₁
  have hw := ChamberAscentBridge.of_return hp heq hsink hy hsur hr hn.le hv h₀ h₁
  exact from_complete u hp ha hr hn hw hv h₀ h₁ (hR v hv h₀ h₁)

end ChamberPhysicalRank
