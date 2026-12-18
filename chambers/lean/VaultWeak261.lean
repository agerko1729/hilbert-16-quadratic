import VaultClimb261
import TraceFair261

/-! All periodic images at the endpoint have contracting returns. -/
open Set
noncomputable section
namespace Chambers.Fence.Fact.Shape
open Chambers.Tests (chart)
variable {u : Shape}

def Shelter.roots (h : u.Shelter) : (chart (u.curve u.start)).BothRoots := by
  let k := u.d-u.c
  have hs : u.start= -k := by unfold start k c;ring
  have hk : u.c<k := by unfold k;linarith only [h.upper]
  have ht := h.rate.trans hk
  refine ⟨u.c/k,1,div_pos h.rate ht,(div_lt_one ht).mpr hk,h.first.ne,?_,?_⟩
  · change u.d= -u.start*(u.c/k+1)
    rw [hs,neg_neg,mul_add,mul_div_cancel₀ _ ht.ne',mul_one]
    unfold k;ring
  change u.c*1= -u.start*(u.c/k)*1
  rw [hs,neg_neg,mul_div_cancel₀ _ ht.ne']

theorem Shelter.weak_strict (h : u.Shelter) : Strict (field (u.F u.start)) M := by
  let p := u.curve u.start
  let w := h.roots
  have hb := h.toBase.ends h.valid
  have he : (chart p).field.eval M=0 := by rw [←Tests.spec,field_eval];exact hb.top
  have hw : w.params.regular := ⟨(one_lt_div w.hr).mpr w.hrs,h.lo.ne',h.hi.ne,
    by change u.q≠ -1;linarith only [h.lo],w.P_ne⟩
  have hg := w.params.L_neg hw (Tests.Both.strong w hb.gap)
  have hd : 0<w.change.scale := inv_pos.mpr (mul_pos (neg_pos.mpr h.first) w.hr)
  have hmap : (w.change.map M).2=w.params.K := by rw [w.ordinate];rfl
  have hy := (zero_lt_one.trans hw.1).trans_eq hmap.symm
  have hc : ContDiff ℝ 3 w.change.map := by
    change ContDiff ℝ 3 (fun z : Plane => w.matrix.apply z + 0)
    unfold FourCycles.Perko.Mat.apply;fun_prop
  rw [F,Tests.spec]
  apply Strict.pull w.change hd hc
  intro G hs P r hr
  by_contra! hh
  have he := w.change.equilibrium he
  obtain ⟨z,hz,hn,⟨t,ht,hper⟩,e⟩ := hr.1
  let L : FourCycles.Loop w.params.field := ⟨z,hz,hn,t,ht,hper⟩
  obtain ⟨l⟩ := FourCycles.NestAnnulus.radius L w.params.chart.hor_T he (e.symm ▸ hs)
  have hM : FourCycles.launch (w.change.map M) l.r ∈ G := e ▸ l.hit
  have hv := FourCycles.Perko.Chart.selfHit he l.pos hr.1 hs hM
  have ha := (FourCycles.Perko.Chart.ray_at he hy l.pos hr.1 hM hv).deriv_eq hr
  have hk := (FourCycles.DoubleParams.positive_hit FourCycles.DoubleParams.crossed_neutral hw h.lo h.hi hg
    he hmap.ge l.pos hv (ha.symm ▸ hh)).1
  exact hmap.le.not_gt hk

theorem Shelter.weak_clean (h : u.Shelter) : ¬neutral (u.F u.start) := by
  have hb := h.toBase.ends h.valid
  have hz := hb.negative h.first.le (by rw [tm,sub_self])
  exact h.weak_strict.clean.no_neutral (fun _ e => hb.surrounds_only hz e)

theorem Shelter.fair (h : u.Shelter) (hf : Hopf.first (u.F u.start) M≠0) : TraceWall.Fair (u.F u.start) := by
  have he := h.toBase.ends h.valid
  apply TraceWall.fair he.simple he.toOval.infinity h.weak_clean he.free
  intro z hz
  rcases he.list z hz.1 with hm|hn
  · rw [hm];exact hf
  exact ((h.south le_rfl).ne' (hn ▸ hz.2.2)).elim
end Chambers.Fence.Fact.Shape
