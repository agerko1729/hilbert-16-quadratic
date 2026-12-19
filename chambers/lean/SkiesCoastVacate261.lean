import SkiesDriftWander261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w:Data} {F:ℝ→Data} {s t:ℝ} {n:ℕ}
theorem weak_turn (h:w.Roots) (ht:Weak w):Turns w:=by
  unfold Turns;rw [ht,zero_pow two_ne_zero];exact mul_pos (by norm_num) h.marked.2.1.2
theorem weak_zero (h:w.Roots) (ht:Weak w):atRate w 0=w:=by
  have hv:rate w=0:=h.tq.symm.trans (by rw [ht,mul_zero])
  rw [←hv,rt_self]
theorem smooth_at (h:Data.Smooth F t) (r:ℝ):Data.Smooth (fun u=>atRate (F u) r) t:=by
  rcases h with ⟨hk,ha,hb,hC,hv,hd⟩
  constructor <;>simp only [atRate,rate,Data.skew,Data.U₁,Data.N] <;>fun_prop
theorem smooth_m (h:Data.Smooth F t):ContinuousAt (fun u=>(F u).m) t:=by
  rcases h with ⟨hk,ha,hb,hC,hv,hd⟩;unfold Data.m Data.N;fun_prop
theorem near_turn (hh:Data.Smooth F t) (hr:(F t).Roots) (hv:Turns (F t)):∀ᶠ u in 𝓝 t,Turns (F u):=by
  have hg : ContinuousAt (fun u=>(F u).f) t := (hh.ct hr).fst
  have hm := smooth_q hh hr
  have ht : ContinuousAt (fun u=>tr (F u).f (F u).q) t :=
    (show Continuous (fun q : Coeff × Plane=>tr q.1 q.2) by unfold tr;fun_prop).continuousAt.comp
      (f:=fun u=>((F u).f,(F u).q)) (hg.prodMk hm)
  have hd : ContinuousAt (fun u=>det (F u).f (F u).q) t :=
    (show Continuous (fun q : Coeff × Plane=>det q.1 q.2) by unfold det;fun_prop).continuousAt.comp
      (f:=fun u=>((F u).f,(F u).q)) (hg.prodMk hm)

  exact (ht.pow 2).eventually_lt (continuousAt_const.mul hd) hv

theorem weak_path (h:w.Roots) (ht:Weak w):
    ∃W:ℝ→Data,Data.Smooth W 0 ∧ W 0=w ∧ ∃ᶠ u in 𝓝 (0:ℝ),(W u).Roots ∧ Weak (W u) ∧ ¬neutral (W u).f:=by
  have hh:=weak_turn h ht
  have hi:∃p,tr w.f p≠0:=⟨w.p,(exclusive h hh).2.1.ne⟩
  obtain ⟨F,hz,hf,hF⟩:=Unfold.Weak.wander h.chart.1 (center_level h).ne' ⟨h.zn.2.1,h.marked.2.1.2,ht⟩ hi
  obtain ⟨W,hw,he,_,hv⟩:=reassemble h hf hz
  refine ⟨_,hw,he,(hF.and_eventually (hv.and (near_turn hw (he.symm ▸ h) (he.symm ▸ hh)))).mono ?_⟩
  rintro u ⟨⟨hr,hm,hn⟩,hp,hs⟩
  obtain ⟨hr,ha⟩:=hp hr
  obtain ⟨q,hq⟩:=hm.push ha.inverse
  obtain rfl:=weak_unique hr hs _ hq
  exact ⟨hr,hq.2.2,mt ha.orbital.carry_neutral hn⟩

def Aligned (w:Data):=0<w.m*eve w
theorem weak_field (h:Backing n s w) (hn:0<n) (hl:Plain w) (hm:Aligned w):
    ∃z,Backing n s z ∧ Plain z ∧ Aligned z ∧ 0<eve w*eve z ∧ ¬neutral (atRate z 0).f ∧ JoinedIn U w.f z.f:=by
  obtain ⟨W,hW,h₀,hh⟩:=weak_path (at_roots h.1.h 0) (at_weak h.1.h)
  let G:=fun u=>atRate (W u) (rate w)
  have hG:Data.Smooth G 0:=smooth_at hW _
  have hz:G 0=w:=by unfold G;rw [h₀,reset,rt_self]
  have ht':∀ᶠ u in 𝓝 (0:ℝ),test (G u)<0 ∧ Plain (G u):=
    ((open_test hG).eventually_lt_const (by dsimp only;rw [hz];exact h.2.1)).and
    (((open_ell hG (hz.symm ▸ h.1.h)).eventually_ne (by rw [hz];exact hl.1)).and
    ((open_eve hG).eventually_ne (by rw [hz];exact hl.2)))
  have he:∀ᶠ u in 𝓝 (0:ℝ),Aligned (G u) ∧ 0<eve w*eve (G u):=by
    have hp:0<(G 0).m*eve (G 0):=by rw [hz];exact hm
    have hq:0<eve w*eve (G 0):=by rw [hz];exact mul_self_pos.mpr hl.2
    exact (((smooth_m hG).mul (open_eve hG)).eventually_const_lt hp).and
      ((continuousAt_const.mul (open_eve hG)).eventually_const_lt hq)
  obtain ⟨u,⟨hr,ht,hk⟩,⟨hu,hp⟩,⟨ha,hb⟩,hj⟩:=(hh.and_eventually (ht'.and (he.and (h.1.kept hn hG hz)))).exists
  obtain ⟨hn,hj,hg⟩:=hj (at_roots hr _)
  refine ⟨G u,⟨hn,hu,?_⟩,hp,ha,hb,?_,hj⟩
  · apply pos_of_mul_pos_left _ (sq_nonneg (tr w.f w.q))
    nlinarith only [mul_pos h.2.2 hg]
  unfold G;rw [reset,weak_zero hr ht];exact hk
end Chambers.Skies.Median.Coast