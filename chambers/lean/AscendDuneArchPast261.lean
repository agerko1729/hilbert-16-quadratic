import AscendDuneArchFlight261
import FocalExit261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

open FourCycles Confinement
open Bautin.Sky.Flight (past)
open Chambers.Angle (spin)
variable {w:Space} {z:ℝ→Space} {u:Flight p}

theorem recent (hz:Trajectory f z) (hw:w∈past z) (he:compact f w=0) {P:Set Space} (hP:P∈𝓝 w) (d:ℝ):
    ∃a≤0,∀t∈Icc (a-d) a,z t∈P:=by
  obtain ⟨x,hx,hh⟩:=mem_closure_iff_seq_limit.mp hw
  choose s hs he' using hx
  let l:Ultrafilter ℕ:=Ultrafilter.of atTop
  let a:=fun n t=>z (t+s n)
  have hg:∀ᶠn in (l:Filter ℕ),Solution f (a n):=Eventually.of_forall (fun n=>hz.solution.shift (s n))
  obtain ⟨y,hy,hm⟩:=Solution.extract hg tendsto_const_nhds
  have h₀:Tendsto (fun n=>a n 0) l (𝓝 w):=by simpa [a,he'] using hh.mono_left (Ultrafilter.of_le _)
  have hc:=tendsto_nhds_unique (hm 0) h₀
  have hv:=hy.const_of_zero (s:=0) (hc.symm ▸ he)
  rw [hc] at hv
  rw [hv] at hm
  obtain ⟨n,hn⟩:=(Chambers.Angle.within_limit tendsto_const_nhds hg hm (isCompact_Icc (a:= -d) (b:=0))
    (fun _ _=>hP)).exists
  refine ⟨s n,hs n,fun t ht=>?_⟩
  have :=hn (t-s n) ⟨by linarith only [ht.1],sub_nonpos.mpr ht.2⟩
  simpa [a] using this

theorem focal_turns (h:Chambers.Angle.focus f w) (hz:Trajectory f z) (hw:w∈past z):
    ∃a b,a<b∧b<0∧(affine (z a)).2<(affine w).2∧(affine w).2<(affine (z b)).2:=by
  let m:=affine w
  have hm:vel f m=0:=(finite_zero h.2.1.ne' h.1.2).2
  obtain ⟨C,hC,hb⟩:=h.spin_bound
  have hp:∀ᶠv in 𝓝 w,0<v.2 ∧ ∀u:Plane,u≠0→C*Local.square u < |Chambers.Angle.spin f v m u| :=
    (continuousAt_snd.eventually_mem (Ioi_mem_nhds h.2.1)).and
      ((show ContinuousAt (fun v:Space=>((f,v),m)) w by fun_prop).eventually hb)
  let L:=Real.pi/C+1
  have hL:0<L:=by unfold L;positivity
  obtain ⟨r,hr,hT⟩:=recent hz hw h.1.2 hp (2*L)
  let v:Plane:=(1,0)
  have hv:v≠0:=by simp [v]
  have step (a:ℝ) (ha:r-2*L≤a) (hb:a+L≤r):
      (∃ t∈Ioo a (a+L),m.2<(affine (z t)).2) ∧ (∃ t∈Ioo a (a+L),(affine (z t)).2<m.2):=by
    have hh (t:ℝ) (ht:t∈Ioo a (a+L)):=hT t ⟨ha.trans ht.1.le,ht.2.le.trans hb⟩
    obtain ⟨⟨s,hs,hs'⟩,⟨t,ht,ht'⟩⟩:=Chambers.Angle.hits (z:=fun t=>affine (z t)-m)
      (D:=fun t=>(z t).2 • vel f (affine (z t))) hv hC
      (show Real.pi/C<a+L-a by unfold L;linarith)
      (fun t ht=>(hz.affine_rate (hh t ht).1.ne').sub_const m) (by
        intro t ht
        obtain ⟨hy,hm'⟩:=hh t ht
        have hu:affine (z t)-m≠0:=sub_ne_zero.mpr (fun e=>hz.affine_moving hy.ne' (e.symm ▸ hm))
        rw [abs_div,abs_of_pos (Local.square_pos hu),le_div_iff₀ (Local.square_pos hu),←Chambers.Angle.spin_secant f (z t) m hm]
        exact (hm' _ hu).le)
    exact ⟨⟨s,hs,by simpa [v,FourCycles.wedge] using hs'⟩,⟨t,ht,by simpa [v,FourCycles.wedge] using ht'⟩⟩
  obtain ⟨a,ha,hA⟩:=(step (r-2*L) le_rfl (by linarith)).2
  obtain ⟨b,hb,hB⟩:=(step (r-L) (by linarith) (by linarith)).1
  exact ⟨a,b,by linarith only [ha.2,hb.1],by linarith only [hb.2,hr],hA,hB⟩

theorem roll (h:Well p m) (hz:Trajectory (model p) z) (hp:past z⊆u.inside)
    (hf:p.field.trace m ^2<4*p.field.det m):
    ∃a b,a<b∧b<0∧(affine (z a)).2<m.2∧m.2<(affine (z b)).2:=by
  by_cases hn:∀v∈past z,affine v≠m
  · exact h.swing hz hp hn
  push Not at hn
  obtain ⟨v,hv,rfl⟩:=hn
  apply focal_turns _ hz hv
  have hy:0<v.2:=(hp hv).1
  have hd:v∈disk:=closure_minimal (by rintro _ ⟨t,_,rfl⟩;exact hz.solution.mem t) disk_compact.isClosed hv
  refine ⟨⟨hd,?_⟩,hy,by simpa [trace,determinant] using hf⟩
  simp [compact,Chambers.radial,hom_affine hy.ne',(evalu ..).symm.trans h.zero]
end Arch

end Chambers.Ascend.Dune
