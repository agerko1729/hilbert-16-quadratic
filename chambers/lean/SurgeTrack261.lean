import SurgeStay261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
open FourCycles Confinement One.Stable Ascend
variable {f:Coeff} {x:ℝ} {G:Set Plane}
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
theorem speed (he:(field f).eval m=0) (hr:HasRay (field f) m x):
    pace ((f,m),x)=deriv (Confinement.delta (field f) m) x:=by
  have ht:=(passes he hr).1.differentiableAt.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x (f,m)).prodMk (hasDerivAt_id' x))
  exact ht.deriv.symm
theorem measured (he:(field f).eval m=0) (hr:HasRay (field f) m x):ContinuousAt pace ((f,m),x):=by
  have hd:ContDiffAt ℝ 1 passage ((f,m),x):=(passes he hr).1.contDiffAt
  exact (hd.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
structure Trip (f:Coeff) (q C:ℝ) (r:Slice) (m:Plane) where
  camp:Camp f q C r m
  v:ℕ→Slice
  n:ℕ→Plane
  params:Tendsto v tail (𝓝 r)
  marks:Tendsto n tail (𝓝 m)
  haul:∀i,Carries f q C (v i) (n i)
  x:ℕ→ℝ
  g:ℕ→Set Plane
  red:∀i,Red q C (v i) (n i) (x i) (g i)
theorem Camp.trip (h:Camp f q C r m):Nonempty (Trip f q C r m):=by
  obtain ⟨v,hv,ht⟩:=mem_closure_iff_seq_limit.mp (mem_closure_iff_frequently.mpr h.here)
  have hh:∀i,Carries f q C (v i).1 (v i).2:=hv
  choose x G hx using fun i=>(hh i).red
  exact ⟨h,_,_,ht.fst_nhds.mono_left tail_le,ht.snd_nhds.mono_left tail_le,hh,x,G,hx⟩
namespace Trip
variable (w:Trip f q C r m)
def flow (i:ℕ):=F q C (w.v i)
def point (i:ℕ):=launch (w.n i) (w.x i)
theorem fields:Tendsto w.flow tail (𝓝 (F q C r)):=(cont q C r).continuousAt.tendsto.comp w.params
theorem ends:∃z,Tendsto w.point tail (𝓝 z) ∧
    ((z=m ∧ tr (F q C r) m=0) ∨ ∃G,(field (F q C r)).PeriodicOrbit G ∧ z∈G):=by
  have h:=w.camp.room
  have hn:=Node.neg_infinity h.inf
  have he:∀ᶠ i in (tail:Filter ℕ),Limit.AffineLocal.Stays (-w.flow i) sky (w.point i):=
    .of_forall fun i=>(w.red i).stay (w.haul i) (w.red i).peg
  obtain ⟨z,hz,hw⟩:=Limit.AffineLocal.held sky_closed w.fields.neg
    (Limit.Inlet.localized (Wheel.simple_rev h.simple) hn)
    (by rw [neg_neg];exact Limit.Inlet.localized h.simple h.inf) hn (area_sky w.camp.area) he
  refine ⟨z,hz,?_⟩
  rcases hw with ⟨he,ht⟩|⟨G,hG,hz⟩
  · rw [Node.neg_vel,neg_eq_zero] at he
    rw [Node.neg_tr,neg_eq_zero] at ht
    have ha:z.2=m.2:=tendsto_nhds_unique hz.snd_nhds (by simpa [point,launch] using w.marks.snd_nhds)
    have hv:z=m:=Prod.ext (by rw [(w.camp.area.abscissa he).2.1,(w.camp.area.abscissa h.zero).2.1,ha]) ha
    exact .inl ⟨hv,hv ▸ ht⟩
  exact .inr ⟨G,Sct.Inlet.neg_periodic hG,hz⟩
end Trip
end Chambers.Rock.Surge