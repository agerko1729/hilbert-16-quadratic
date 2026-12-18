import SingleLift261
import SingleUnpack261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Arch
variable {g j x a t J X b u : ℝ}
theorem Lift.join (h : Lift g j x a t) (k : Lift g J X b u) (ht : 0<t) (hu : 0<u) :
    JoinedIn Twin.Pair.mixed (make g j x a t).boat (make g J X b u).boat := by
  let p := Binest.Simul.mix j J
  let q := Binest.Simul.mix x X
  let V := fun s => limit (p s) (q s) + a + b
  have hp : Continuous p := Binest.Simul.blending _ _
  have hq : Continuous q := Binest.Simul.blending _ _
  have H (s) (hs : s∈unitInterval) : Floor g (p s) (q s) := by
    refine ⟨h.unit,Binest.Simul.above h.pos k.pos hs,?_,Binest.Simul.above h.l k.l hs,Binest.Simul.below h.r k.r hs⟩
    have hu := Binest.Simul.above h.polar k.polar hs
    unfold p Binest.Simul.mix at *
    linarith only [hu]
  have hs (s) (hs : s∈unitInterval) : ContinuousAt V s := by
    have hz := (H _ hs).fee.ne'
    have hv : Continuous (fun s => Q (p s) (q s)) := by unfold Q mass;fun_prop
    unfold V limit;fun_prop (disch := exact hz)
  have hv (s) (hs : s∈unitInterval) : Lift g (p s) (q s) (V s) 0 := by
    have hd : limit (p s) (q s)<V s := by unfold V;linarith only [h.high,k.high]
    obtain ⟨ha,hb⟩ := (H _ hs).rich hd
    exact (H _ hs).lift ha hb
  have he (s) (hs : s∈unitInterval) : a+b<V s := by
    unfold V limit
    linarith only [div_nonneg (sq_nonneg (p s-2)) (H _ hs).fee.le]
  obtain ⟨r,hr,hr',hg⟩ := h.climb ht (show a≤V 0 by linarith only [he 0 (by norm_num),k.high])
  obtain ⟨l,hl,hl',hk⟩ := k.climb hu (show b≤V 1 by linarith only [he 1 (by norm_num),h.high])
  have hj := strip p q V (fun t ht => ⟨hp.continuousAt,hq.continuousAt,hs t ht⟩) hv
    (by simpa [p,q,Binest.Simul.start] using hr) (by simpa [p,q,Binest.Simul.finish] using hl) hr' hl'
  simp only [p,q,Binest.Simul.start,Binest.Simul.finish] at hj
  exact hg.trans (hj.trans hk.symm)
theorem connected {v w : Well} (hv : v.Stream) (hw : w.Stream)
    (ha : 0<v.A) (hb : 0<w.A) (he : v.g=w.g) : JoinedIn Twin.Pair.mixed v.boat w.boat := by
  obtain ⟨j,x,t,h,ht,hj⟩ := unpack hv ha
  obtain ⟨J,X,u,k,hu,hk⟩ := unpack hw hb
  rw [←he] at k hk
  rw [←hj,←hk]
  exact h.join k ht hu
end Chambers.Flank.Arch