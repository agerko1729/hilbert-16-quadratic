import SkiesWaveRails261
import SkiesWaveAbsence261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Chambers.Affine Trine Wheel
variable {p C D R s z u:ℝ} {x:Box} {q:Plane} {G K:Set Plane} {f:Coeff} {w:Data}
theorem field_ct (p C:ℝ):Continuous (fun x:Box×ℝ=>(F p C x.1 x.2).f):=by
  let W:=fun x:Box×ℝ=>(F p C x.1 x.2).row 1
  let u:=fun x:Box×ℝ=>(F p C x.1 x.2).m/1
  have hu:Continuous u:=by simp only [u,atRate,rate,F,data,a,b,c,cut,Data.m,Data.N,Data.U₁,Data.skew];fun_prop
  have hb:Continuous (fun x:Box×ℝ=>(W x).base):=by
    apply continuous_pi;intro i
    fin_cases i <;> simp [FourRoots.Row.base,FourRoots.Row.data,Duet.Hyper.Data.make,Chart.rect,
      Duet.Hyper.Data.j,Duet.Hyper.Data.d,Duet.Hyper.Data.e,Duet.Hyper.Data.c,W,Data.row,atRate,F,data,a,b,c,cut,Data.skew] <;>fun_prop
  have hc:Continuous (fun v:Coeff×ℝ=>Chart.Tilt.move v.1 v.2):=
    SaddleForm.left_cont continuous_fst (by unfold Chart.Tilt.matrix;fun_prop)
  change Continuous (fun x=>Chart.Tilt.move (W x).base (u x))
  exact hc.comp (f:=fun x=>((W x).base,u x)) (hb.prodMk hu)

theorem zeroF (hc:0<C) (hx:Base p x):F p C x 0=data p C x:=by
  rw [F,mul_zero,weak_zero (hx.roots hc) (hx.weak hc)]
theorem near_base (hx:Base p x):∀ᶠ y in 𝓝 x,Base p y:=by
  have h₁:Continuous b:=by unfold b;fun_prop
  have h₂:Continuous c:=by unfold c;fun_prop
  filter_upwards [h₁.continuousAt.eventually_const_lt hx.gap,
    h₁.continuousAt.eventually_lt continuousAt_fst hx.outer,h₂.continuousAt.eventually_const_lt hx.side] with y ha hb hc
  exact ⟨hx.power,ha,hb,hc⟩
theorem Range.south (hx:Range p x) (hc:0<C):test (data p C x)<0:=by
  have he:1<p*b x:=by
    apply lt_of_mul_lt_mul_left _ hx.toBase.ap.le
    have hv:=hx.width;unfold B at hv
    linarith only [hv,hx.gap]
  change k p*C-(k p-1)*(C+C*b x)<0
  unfold k;linarith only [mul_lt_mul_of_pos_left he hc]
theorem common (h:w.Roots) (ht:tr w.f w.q^2≤4*det w.f w.q) (hu:test w<0):Limit.SaddleProduct.Common w.f:=by
  intro M N
  obtain ⟨p,hp⟩:=choice h 1 (.inl rfl)
  obtain ⟨x,hx,hx',ha,hb⟩:=source_end h (pivot' h ht M) hu p hp
  obtain ⟨y,hy,hy',hc,hd⟩:=source_end h (pivot' h ht N) hu p hp
  have he:x.2=y.2:=(sq_eq_sq₀ hx'.le hy'.le).mp (mul_left_cancel₀ (show 1+p.z^2≠0 by positivity) (hb.trans hd.symm))
  have hg:x=y:=Prod.ext (by rw [ha,hc,he]) he
  exact ⟨(x,0),hx,by rwa [hg]⟩

theorem localize (hc:0<C) (hx:Range p x) {q m:Plane} (hz:0<1+q.1) (he:xy C q.1 q.2+mark C=m)
    (hv:vel (data p C x).f m=0) {S:Set Plane} (hS:S∈𝓝 m):
    ∃r>0,∀ᶠu:Box×ℝ in 𝓝 (x,0),∀v∈Metric.ball q r,∀G,Orb p C u.1 u.2 G→xy C v.1 v.2+mark C∈G→
      0<det (data p C x).f m∧G⊆S:=by
  have h:=hx.toBase.roots hc
  have ht:=weak_turn h (hx.toBase.weak hc)
  have hu:=hx.south hc
  have hh:∀N:Network (data p C x).f,Lift.up m∉N.knots:=
    fun N hn=>(up_pos m).ne' ((is_coastal h (pivot h ht N) hu).1 _ hn)
  have hp:=Limit.SaddleProduct.shrinks_here h.regular_roots h.chart.infty.1 (common h ht.le hu) hv hh hS
  let P:=fun u:(Box×ℝ)×Plane=>((F p C u.1.1 u.1.2).f,xy C u.2.1 u.2.2+mark C)
  have hg:ContinuousAt P ((x,0),q):=
    ((field_ct p C).comp continuous_fst).continuousAt.prodMk
      (((chart_c hc hz).comp (x:=((x,0),q)) (f:=Prod.snd) continuousAt_snd).add continuousAt_const)
  have hk:P ((x,0),q)=((data p C x).f,m):=by dsimp only [P];rw [zeroF hc hx.toBase,he]
  obtain ⟨U,hU,V,hV,hP⟩:=mem_nhds_prod_iff.mp (hg.tendsto.eventually (hk.symm ▸ hp))
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.mp hV
  exact ⟨r,hr,Filter.Eventually.mono hU (fun u hu v hv G hG hp=>hP (show (u,v)∈U×ˢV from ⟨hu,hR hv⟩) G hG.orbit hp)⟩
theorem dead (h:w.Roots):det w.f w.s<0:=by
  by_contra! hh
  rcases h.marks (Pole.saddle_zero h) hh with hh|hh|hh
  all_goals have he:=congrArg Prod.fst hh
  all_goals simp only [Data.seat,Data.zenith,Data.pole,Data.mark] at he
  all_goals linarith only [h.hA,h.hB,h.posB,h.v,he]
end Chambers.Skies.Median.Coast.Wave