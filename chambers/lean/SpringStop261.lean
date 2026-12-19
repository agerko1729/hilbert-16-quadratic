import SpringReserve261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
def carries (f:Coeff) (p:Raw) (m:Plane):=Double p m ∧ JoinedIn U f p.make
def course (f:Coeff) (p:Raw) (N:ℝ):Set ℝ:={t|∃m,carries f (slide p N t) m}
theorem stays (h:Double p m):∀ᶠw in 𝓝 p.make,∃u,Corners.Loaded 2 w u ∧ 0<tr w u:=by
  obtain ⟨a,ha⟩:=Zeros.branch_exists h.1.zero ((good_det h.view.2.2).trans_eq (field_det ..)).ne'
  have hm:Tendsto (fun g:Coeff=>(g,a g)) (𝓝 p.make) (𝓝 (p.make,m)):=by
    have hh:=tendsto_id.prodMk_nhds ha.continuous.tendsto
    rw [ha.start] at hh;exact hh
  filter_upwards [Duet.Hyper.near_join h.1.live,ha.solves,hm.eventually (Capture.mark_constant h.1.live h.1.zero),
    hm.eventually (continuousAt_snd.snd.eventually_const_lt h.1.pos),
    hm.eventually (Zeros.tr_continuous.continuousAt.eventually_const_lt h.2)] with g hg hv hn hy ht
  exact ⟨a g,⟨hg.target_mem,hv,hy,ht.ne',(hn hv).trans h.1.full⟩,ht⟩
theorem continues (h:t∈course f p N):∀ᶠs in 𝓝 t,s∈course f p N:=by
  obtain ⟨m,hm,hj⟩:=h
  have hc:ContinuousAt (line p N) t:=(grade p N).continuous.continuousAt
  filter_upwards [hc.eventually (stays hm),hc.eventually (Duet.Hyper.near_join hm.1.live)] with s hs hk
  obtain ⟨u,hu,ht⟩:=hs
  exact ⟨u,⟨hu,ht⟩,hj.trans hk⟩
structure Stop (f:Coeff) (p:Raw) (M N:ℝ):Prop where
  family:Family p M N
  approach: (0:ℝ)∈closure (course f p N)
  past:∀s∈course f p N,s<0
theorem arrive (h:Family p M N) (hd:Double p m):∃ t>0,Stop p.make (slide p N t) M N:=by
  let W:=course p.make p N
  have hz:0∈W:=by
    change ∃m,carries p.make (slide p N 0) m
    rw [begin];exact ⟨m,hd,JoinedIn.refl hd.1.live⟩
  have hb:BddAbove W:=by
    refine ⟨reserve p M N,fun a ha=>?_⟩
    have hv:=(h.moves a).supplies ha.choose_spec.1
    rw [h.consumes] at hv
    exact (sub_pos.mp hv).le
  let t:=sSup W
  have H (u:ℝ) (hu:u∈W):u<t:=by
    obtain ⟨a,ha,hk⟩:=((continues hu).filter_mono (nhdsWithin_le_nhds (s:=Ioi u)) |>.and self_mem_nhdsWithin).exists
    exact lt_of_lt_of_le hk (le_csSup hb ha)
  refine ⟨t,H _ hz,h.moves t,?_,?_⟩
  · have hh:t∈closure W:=csSup_mem_closure ⟨0,hz⟩ hb
    have hu:Tendsto (fun s:ℝ=>s-t) (𝓝 t) (𝓝 0):=by
      have hv:Continuous (fun s:ℝ=>s-t):=by fun_prop
      simpa only [sub_self] using hv.tendsto t
    apply mem_closure_iff_frequently.mpr
    apply hu.frequently
    apply (mem_closure_iff_frequently.mp hh).mono
    intro s he
    change ∃m,carries p.make (slide (slide p N t) N (s-t)) m
    rw [relay,show t+(s-t)=s by ring]
    exact he
  intro s he
  change ∃m,carries p.make (slide (slide p N t) N s) m at he
  rw [relay] at he
  linarith only [H _ he]
end Chambers.Rock.Spring