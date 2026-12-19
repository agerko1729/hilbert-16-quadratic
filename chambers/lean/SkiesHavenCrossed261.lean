import SkiesHavenAttained261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
open Coast Chart
variable {w:Data} {x:Coeff×Plane} {s:ℝ} {f:Coeff}
def put (t:ℝ) (z:Coeff×Plane):Coeff×Plane:=(Tilt.move z.1 t,z.2)
theorem put_ct (s:ℝ):Continuous (put s):=
  (SaddleForm.left_cont continuous_fst continuous_const).prodMk continuous_snd
theorem weak_move (h:w.Roots) (ht:Weak w) (s:ℝ):(atRate w s).f=Tilt.move w.f s:=by
  have hs:rate w=0:=by rw [rate,←h.tq,ht,mul_zero]
  rw [atRate,hs,sub_zero,h.tilt]
def Crossed (f:Coeff) (z:Coeff×Plane):=∃t<0,JoinedIn U f (Tilt.move z.1 t)∧1<(sizes (Tilt.move z.1 t) z.2).2
theorem crossed_iff (h:w.Roots) (ht:Weak w) (hu:test w<0) (hm:w.m<0):
    Crossed f (w.f,w.q)↔Holds (-1) w f:=by
  have hr:rate w=0:=by rw [rate,←h.tq,ht,mul_zero]
  constructor
  · rintro ⟨s,hs,hj,hv⟩
    change JoinedIn U f (Tilt.move w.f s) at hj
    change 1<(sizes (Tilt.move w.f s) w.q).2 at hv
    rw [←weak_move h ht s] at hj hv
    have hk:0<rate (atRate w s)*(atRate w s).m:=by
      rw [Gust.at_m,hr,sub_zero,rt];exact mul_pos_of_neg_of_neg hs (add_neg hm hs)
    exact ⟨s,⟨Twins.of_count (at_roots h s) hu hk hv,by rw [rt];simpa using hs⟩,hj⟩
  rintro ⟨s,hv,hj⟩
  have hs:=hv.2;rw [rt] at hs
  have hw:=hv.1.size;rw [weak_move h ht] at hw hj
  change sizes (Tilt.move w.f s) w.q=(2,2) at hw
  exact ⟨s,by simpa using hs,hj,by dsimp only;rw [hw];norm_num⟩
theorem Crossed.near (h:Crossed f x):∀ᶠz in 𝓝 x,vel z.1 z.2=0→Crossed f z:=by
  obtain ⟨t,ht,hj,hg⟩:=h
  have hs:=hj.target_mem
  have hv:∀ᶠz in 𝓝 (put t x),vel z.1 z.2=0→1<(sizes z.1 z.2).2:=
    (nest_lower' (nonneutral hs) x.2).mono (fun z hz h=>hg.trans_le (hz h))
  have hi:∀ᶠz in 𝓝 x,JoinedIn U (Tilt.move x.1 t) (Tilt.move z.1 t):=
    ((put_ct t).fst.tendsto x).eventually (joined_close hs)
  filter_upwards [(put_ct t).continuousAt.eventually hv,hi] with z hz hu he
  refine ⟨t,ht,hj.trans hu,hz ?_⟩
  change z.2∈zeros (Tilt.move z.1 t)
  rw [Tilt.fixed];exact he
end Chambers.Skies.Median.Haven