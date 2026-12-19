import SurgePulse261
import SurgeRide261
import SurgeBranch261
import SurgeRaise261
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
namespace Fold
open Ascend.Basin.Shove (Key)
variable {v:Key} {t:ℝ}
variable (z:Camp f q C r m)
include z in
theorem falls (hy:K r<m.2) (hx:x∈hits (field (F q C r)) m)
    (hn:deriv (Confinement.delta (field (F q C r)) m) x=0):
    iteratedDeriv 2 (Confinement.delta (field (F q C r)) m) x<0:=by
  have he:(field (F q C r)).eval m=0:=(field_eval ..).trans z.zero
  rw [delta_eq hx.1 he,sub_eq_zero] at hn
  have hu:(field (F q C r)).FirstHit (markRay m) (launch m x) (launch m x):=by
    simpa only [sub_eq_zero.mp hx.2] using hx.1.hit
  rw [delta_second hx.1 he]
  exact ((ChamberNegative.both_neutral z.area.small he z.top hx.1.pos hu hn).resolve_right
    (fun h=>hy.not_ge h.1.2.le)).2
def afloat (q C:ℝ) (v:Slice×Plane):=(chart q C v.1).SmallRegion ∧ K v.1<v.2.2 ∧ v.2∈(field (F q C v.1)).good
include z in
theorem afloat_near (hy:K r<m.2) (hg:m∈(field (F q C r)).good):
    ∀ᶠv in 𝓝 (r,m),vel (F q C v.1) v.2=0 → afloat q C v:=by
  filter_upwards [Sweep.baseFocus hg,continuousAt_fst.fst.eventually_lt continuousAt_snd.snd hy,
    continuousAt_fst.fst.eventually_const_lt z.area.zone] with v hv ha hb he
  exact ⟨range_small z.area hb,ha,(field_eval ..).trans he,by simpa only [field_trace,field_det] using (show tr _ _^2<4*det _ _ from hv)⟩
abbrev Row:=(Slice×ℝ)×ℝ
def sail (d:Slice) (v:Row):=road v.1.1 d v.2
def entry (q C:ℝ) (d:Slice) (a:Coeff→Plane) (v:Row):=recorded a (F q C (sail d v),v.1.2)
variable {a:Coeff→Plane} {d:Slice}
theorem journey:ContDiff ℝ ω (sail d):=by unfold sail road;fun_prop
theorem harbor (hb:Zeros.Branch (F q C r) m a):entry q C d a ((r,x),0)=((F q C r,m),x):=by
  simp [entry,sail,recorded,hb.start]
theorem steady (ha:AnalyticAt ℝ a (F q C r)):AnalyticAt ℝ (entry q C d a) ((r,x),0):=by
  have hs:AnalyticAt ℝ (F q C ∘ sail d) ((r,x),0):=(cont q C r).comp_of_eq journey.contDiffAt.analyticAt (by simp [sail])
  exact (ready (x:=x) ha).comp_of_eq (hs.prod (analyticAt_snd.comp analyticAt_fst)) (by simp [sail])
include z in
theorem water (hb:Zeros.Branch (F q C r) m a) (hy:K r<m.2) (hg:m∈(field (F q C r)).good):
    ∀ᶠv:Row in 𝓝 ((r,x),0),afloat q C (sail d v,a (F q C (sail d v))):=by
  have ht:Tendsto (sail d) (𝓝 ((r,x),0)) (𝓝 r):=by
    simpa [sail] using (journey (d:=d)).continuous.tendsto ((r,x),0)
  have hu:=(cont q C r).continuousAt.tendsto.comp ht
  have hv:=hb.continuous.tendsto.comp hu
  rw [hb.start] at hv
  filter_upwards [(ht.prodMk_nhds hv).eventually (afloat_near z hy hg),hu.eventually hb.solves] with v h k
  exact h k
end Fold
end Chambers.Rock.Surge