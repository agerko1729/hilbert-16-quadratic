import SkiesEchoPeak261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Echo
open Chambers.Affine Trine
variable {p C R:ℝ} {x y:Box}
open Duet.Hyper.Data (mix)
theorem ramp {x y t:ℝ} (hx:0<x) (hy:0<y) (ht:t∈Icc 0 1):0<mix x y t:=by
  simpa [mix] using FourRoots.Row.mix_lt hx hy ht
theorem Peak.joins {q D:ℝ} (hc:0<C) (hd:0<D) (hx:Peak p x) (hy:Peak q y):
    Lane (-1) (data p C x) (data q D y):=by
  let A:=mix (a x) (a y)
  let B:=mix (b x) (b y)
  let E:=mix C D
  let G:=mix (gain p x) (gain q y)
  let F:=fun u=>crown (E u) (A u) (B u) (G u)
  have hk (u:ℝ) (hu:u∈Icc 0 1):Peak (rise (A u) (B u) (G u)) (body (A u) (B u) (G u)):=
    build (ramp hx.gap hy.gap hu) (FourRoots.Row.mix_lt hx.outer hy.outer hu) (ramp hx.gains hy.gains hu)
  have hh (u:ℝ) (hu:u∈Icc 0 1):Data.Smooth F u:=by
    have ha:A u≠0:=(ramp hx.ap hy.ap hu).ne'
    have hb:B u≠0:=(ramp hx.gap hy.gap hu).ne'
    have hg:G u≠0:=(ramp hx.gains hy.gains hu).ne'
    have hv (m n:ℝ):ContinuousAt (mix m n) u:=by unfold mix;fun_prop
    have hA:ContinuousAt A u:=hv _ _
    have hB:ContinuousAt B u:=hv _ _
    have hG:ContinuousAt G u:=hv _ _
    have hE:ContinuousAt E u:=hv _ _
    constructor <;>simp only [F,crown,data,cut,body,a,b,c,k,tall,rise] <;>fun_prop (disch:=assumption)
  have hj:=Median.arc zero_le_one hh (fun t ht=>(hk t ht).roots (ramp hc hd ht)) (fun t ht=>(hk t ht).lift (ramp hc hd ht))
  have h₁:F 0=crown C (a x) (b x) (gain p x):=by simp [F,E,A,B,G,mix]
  have h₂:F 1=crown D (a y) (b y) (gain q y):=by simp [F,E,A,B,G,mix]
  rw [h₁,h₂] at hj
  exact ((hx.climbs hc).trans hj).trans (hy.climbs hd).symm
theorem Summit.joins {w z:Data} (h:Summit w) (g:Summit z):Lane (-1) w z:=by
  obtain ⟨p,C,x,hC,hP,h₁⟩:=h
  obtain ⟨q,D,y,hD,hQ,h₂⟩:=g
  exact (h₁.trans (Peak.joins hC hD hP hQ)).trans h₂.symm
theorem connected {w z:Data} (hw:w.Roots) (hz:z.Roots) (hu:test w≤0) (hv:test z≤0) (he:0<ell w) (hf:0<ell z)
    (hs:Hopf.Clean w.f w.q) (ht:Hopf.Clean z.f z.q):Lane (-1) w z:=
  (clear_summit hw hu he hs).joins (clear_summit hz hv hf ht)
end Chambers.Skies.Median.Coast.Wave.Echo