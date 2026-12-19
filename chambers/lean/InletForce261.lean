import InletRidge261

/-! On the strip, a velocity rescaling gives a pressure
    proportional to the squared transverse component. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Hit
variable {z:ℝ→Plane} {a:Sheet} {T:ℝ}
theorem Lap.follows (h:Lap f x T z) (hp:(field f).PeriodicOrbit G) (he:peg x∈G)
    (hs:s∈Icc 0 T):z s∈G:=by
  obtain ⟨w,hw,_,_,rfl⟩:=hp
  obtain ⟨v,hv⟩:=he
  have hh:=FourCycles.Field.segment_unique h.ode (fun t _=>hw.shift v t) (by simpa [h.start] using hv.symm) hs
  exact ⟨_,hh.symm⟩
def Y (p:Plane):=1+p.2
def Q (p:Plane):=1-(1-p.1)*Y p
def energy (p:Plane):=Q p^2/Y p
def grad (f:Coeff) (p:Plane):=2*Q p*(vel f p).1-2*(1-p.1)*energy p-Q p^3/(Y p)^2
theorem dif (hz:HasDerivAt z (vel (a.F t) (z s)) s) (hY:Y (z s)≠0):
    HasDerivAt (energy ∘ z) (grad (a.F t) (z s)) s:=by
  have dx:HasDerivAt (fun u=>(z u).1) _ _:=hz.fst
  have dy:HasDerivAt (fun u=>(z u).2) _ _:=hz.snd
  rw [a.transverse] at dy
  have dY:HasDerivAt (Y ∘ z) (Q (z s)) s:=dy.const_add 1
  have dQ:HasDerivAt (Q ∘ z) _ _:=((dx.const_sub 1).fun_mul dY).const_sub 1
  refine ((dQ.fun_pow 2).div dY hY).congr_deriv ?_
  simp [grad,energy,comp_apply]
  field_simp;ring
theorem upQ (x:ℝ):Q (peg x)=x:=by simp [Q,Y,peg]
theorem proof_down (h:Root (a.F t) x) (hw:t^2≤4*a.Δ) {ψ P:Plane→ℝ}
    (hp:∀G,(field (a.F t)).PeriodicOrbit G → FourCycles.Surrounds G 0 → ∀p∈G,
      0<P p ∧ ContinuousAt P p ∧ ∀z:ℝ→Plane,∀s,z s=p → HasDerivAt z (vel (a.F t) p) s →
        HasDerivAt (ψ ∘ z) (tr (a.F t) p*ψ p+wedge (vel g p) (vel (a.F t) p)+energy p*P p) s):
    ∃b,fderiv ℝ D (a.F t,x) (g,b)<0:=by
  obtain ⟨G,hG,hx⟩:=h.orbit (a.mark _).1
  have hs:=(a.peg_polar hw hG hx).1
  have hv:((field (a.F t)).eval (peg x)).2=x:=by rw [field_eval,a.transverse];simp [peg]
  refine ⟨ψ (peg x)/x,descent h.1 (a.mark _).1 h.2 (h.radius.trans_eq hv.symm) ?_⟩
  intro T z hz
  have hg (s:ℝ) (he:s∈Icc 0 T):=hp G hG hs _ (hz.follows hG hx he)
  have hi (s:ℝ) (he:s∈Icc 0 T):0<Y (z s):=a.high hG hs _ (hz.follows hG hx he)
  have hd (s:ℝ) (he:s∈Icc 0 T):HasDerivAt z (vel (a.F t) (z s)) s:=by rw [←field_eval];exact hz.ode s he
  refine ⟨ψ ∘ z,fun s=>energy (z s)*P (z s),?_,?_,fun s he=>(hg s he).2.2 z s rfl (hd s he),?_,?_,?_⟩
  · rw [comp_apply,hz.start,hv,div_mul_cancel₀ _ h.radius.ne']
  · simp only [comp_apply,hz.start,hz.stop]
  · intro s he;exact ((dif (hd s he) (hi s he).ne').continuousAt.mul
      ((hg s he).2.1.comp (hd s he).continuousAt)).continuousWithinAt
  · intro s he;exact mul_nonneg (div_nonneg (sq_nonneg _) (hi s he).le) (hg s he).1.le
  have h₀:(0:ℝ)∈Icc 0 T:=⟨le_rfl,hz.pos.le⟩
  refine ⟨0,h₀,mul_pos (div_pos ?_ (hi 0 h₀)) (hg 0 h₀).1⟩
  rw [hz.start,upQ];exact sq_pos_of_pos h.radius
end Hit
namespace Sheet
open Chambers.Sct.Inlet.Hit (Q Y energy grad)
variable (a:Sheet)
def lost (t:ℝ):= -a.atTrace a.u t-2*(1-a.u)*a.q*(a.v+a.w-a.u-1)
def melt (t:ℝ):Coeff:=![0,a.lost t,-a.lost t+2*a.Δ,-2*a.q,a.lost t-2*(a.B-1),-2*a.C,0,0,0,0,0,0]
def pressure (p:Plane):=2*a.q*a.wall p+gap a.u p*(1/Y p+a.u+a.q*(1+a.w-a.v-a.u))
set_option maxHeartbeats 1200000 in
theorem adjoint (p:Plane) (h:Y p≠0):
    -grad (a.F t) p=tr (a.F t) p*(-energy p)+wedge (vel (a.melt t) p) (vel (a.F t) p)+energy p*a.pressure p:=by
  unfold grad pressure energy wedge
  field_simp
  simp [Q,Y,F,vel,hom,melt,lost,tr,wall,gap,B,C,Δ,atTrace]
  ring
variable {a}
theorem Inner.melts (h:a.Inner) (hv:a.Valid) (hn:a.σ t≠0) (hw:t^2≤4*a.Δ) (hx:Hit.Root (a.F t) x):
    ∃b,fderiv ℝ Hit.D (a.F t,x) (a.melt t,b)<0:=by
  apply Hit.proof_down (ψ:=fun p=> -energy p) (P:=a.pressure) hx hw
  intro G hG hs p hp
  have hh:=h.wall hn hG hs p hp
  have hY:0<Y p:=a.high hG hs p hp
  have hξ:=h.gaps (h.strip hG hs hp)
  have hL:0<1+a.w-a.v-a.u:=by linarith only [h.2.1,hv.sorted.2.1]
  refine ⟨add_pos (mul_pos (mul_pos two_pos hv.1.1) hh)
    (mul_pos hξ.1 (add_pos (add_pos (one_div_pos.mpr hY) h.1) (mul_pos hv.1.1 hL))),?_,?_⟩
  · have hn:1+p.2≠0:=hY.ne'
    unfold pressure Sheet.wall gap Y;fun_prop
  rintro z s rfl hz
  rw [←a.adjoint _ hY.ne']
  exact (Hit.dif hz hY.ne').neg
end Sheet
end Chambers.Sct.Inlet
