import StrandAscent261

/-! The upper choice of the tangent speed at
    a saddle loop grows at most linearly in C
    on compact intervals of A. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
open ChamberWeakPath (bound)
open ChamberSecant (margin)
def cost (p:Params):=p.k*((1+2*p.q)*(1+p.A)-5)*8/
    ((p.k-p.q*p.A)^2*(-ChamberResponse.yA p)*margin p.p p.q)
def tariff (p:Params):=p.γ/p.k+p.γ*p.f p.p/((1-p.p)*p.q)
def fine (p:Params):=|cost p| *(1+|tariff p|)

theorem exact_cost (h:Wall p):bound p=cost p*(p.C+tariff p):=by
  have he:p.θ*(1+ChamberWeakWall.scale p)=p.C+tariff p:=by
    rw [mul_add,mul_one]
    unfold ChamberWeakWall.scale tariff
    rw [h.cubic]
    have hh:=h.cubic.symm.trans (Saddle.theta_eq _)
    have hk:(p.β*p.f p.p)*(p.γ/(p.β*(1-p.p)*p.q))=p.γ*p.f p.p/((1-p.p)*p.q):=by
      have hb:=h.bp.ne';field_simp
    rw [hk,hh];ring
  unfold bound ChamberWeakPath.X cost
  rw [←he]
  simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem accrued (h:Wall p):max 0 (bound p)≤fine p*(1+p.C):=by
  have hc:=h.cp
  apply max_le (by unfold fine;positivity)
  rw [exact_cost h]
  apply (le_abs_self _).trans
  rw [abs_mul,fine,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_add_le ..).trans (by rw [abs_of_pos hc];nlinarith only [mul_nonneg hc.le (abs_nonneg (tariff p))])

def flat (q A:ℝ):=decode (tower ((q,1),A))
theorem common (q C A:ℝ):fine (decode (tower ((q,C),A)))=fine (flat q A):=rfl
theorem continuous_margin (h:Wall p):ContinuousAt (fun t:ℝ=>margin t p.q) p.p:=by
  have hh:=ChamberSecant.margin_pos h.shape
  have hd:ChamberSecant.d p.p p.q≠0:=h.shape.d0.ne'
  have hm:ChamberSecant.m p.p p.q≠0:=h.shape.m0.ne'
  have he:4*(2+ChamberSecant.extra p.p p.q p.p)≠0:=by
    intro e;rw [margin,e,div_zero] at hh;exact lt_irrefl _ hh
  have hi:ContinuousAt (fun t:ℝ=>ChamberSecant.extra t p.q t) p.p:=by
    unfold ChamberSecant.extra ChamberSecant.Z ChamberSecant.m ChamberSecant.d
    fun_prop (disch:=assumption)
  unfold margin ChamberSecant.m
  fun_prop (disch:=assumption)
theorem continuous_fine {q A:ℝ} (h:Wall (flat q A)):ContinuousAt (fun a=>fine (flat q a)) A:=by
  have ha:0<A:=h.apos
  have hm:0<margin (A/(1+A)) q:=ChamberSecant.margin_pos h.shape
  have hz:0<1-q-q*A:=ChamberWeakPath.pos h
  have ht:0< -(2/(1+A)-(1-q)):=neg_pos.mpr (ChamberWeakPath.negative h)
  have hq:q≠0:=h.nz
  have hu:0<1-A/(1+A):=sub_pos.mpr h.phi
  have hk:0<1-q:=h.kpos
  have hc:ContinuousAt (fun t:ℝ=>t/(1+t)) A:=by fun_prop (disch:=positivity)
  have hh:ContinuousAt (fun t:ℝ=>margin (t/(1+t)) q) A:=
    (continuous_margin h).comp (f:=fun t:ℝ=>t/(1+t)) (x:=A) hc
  unfold fine cost tariff ChamberResponse.yA Params.p Params.γ Params.t Params.f Params.k flat decode tower paint
  dsimp only
  fun_prop (disch:=positivity)

theorem allowance {q a b:ℝ} (hq:0<q) (hu:q<1/3) (ha:start q<a) (hb:b<lim q):
    ∃L>0,∀ A∈Icc a b,∀ C>0,max 0 (bound (decode (tower ((q,C),A))))≤L*(1+C):=by
  have hd (A:ℝ) (hA:A∈Icc a b) (C:ℝ) (hC:0<C):Domain ((q,C),A):=
    ⟨hq,hu,hC,ha.trans_le hA.1,hA.2.trans_lt hb⟩
  have hc:ContinuousOn (fun A=>fine (flat q A)) (Icc a b):=
    fun A hA=>(continuous_fine (hd A hA 1 one_pos).wall).continuousWithinAt
  obtain ⟨L,hL⟩:=(isCompact_Icc.image_of_continuousOn hc).bddAbove
  refine ⟨max 1 L,lt_of_lt_of_le zero_lt_one (le_max_left ..),fun A hA C hC=>?_⟩
  have hh:=accrued (hd A hA C hC).wall
  rw [common] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right ((hL (mem_image_of_mem _ hA)).trans (le_max_right ..)) (add_pos one_pos hC).le)
end Chambers.Sct.Jump.Fade
