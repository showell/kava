unit kava_runtime;
{$mode objfpc}{$H+}{$Q-}{$R-}

interface

procedure Diagnostic_text(const text: AnsiString);
procedure Diagnostic_signed(value: Int64);
procedure Diagnostic_unsigned(value: Int64);
procedure Diagnostic_end(status: LongInt);
procedure Trap(const text: AnsiString; status: LongInt);
procedure Enter_call(limit: Int64; const text: AnsiString; status: LongInt);
procedure Leave_call;
function Add_narrow(a, b, least, largest: Int64; const text: AnsiString; status: LongInt): Int64;
function Add_i64(a, b: Int64; const text: AnsiString; status: LongInt): Int64;
function Add_u64(a, b: Int64; const text: AnsiString; status: LongInt): Int64;
function Subtract_narrow(a, b, least, largest: Int64; const text: AnsiString; status: LongInt): Int64;
function Subtract_i64(a, b: Int64; const text: AnsiString; status: LongInt): Int64;
function Subtract_u64(a, b: Int64; const text: AnsiString; status: LongInt): Int64;
function Multiply_narrow(a, b, least, largest: Int64; const text: AnsiString; status: LongInt): Int64;
function Multiply_i64(a, b: Int64; const text: AnsiString; status: LongInt): Int64;
function Multiply_u64(a, b: Int64; const text: AnsiString; status: LongInt): Int64;
function Divide_signed(a, b, least: Int64; const overflow_text: AnsiString; overflow_status: LongInt; const zero_text: AnsiString; zero_status: LongInt): Int64;
function Divide_unsigned(a, b: Int64; const zero_text: AnsiString; zero_status: LongInt): Int64;
function Remainder_signed(a, b: Int64; const zero_text: AnsiString; zero_status: LongInt): Int64;
function Remainder_unsigned(a, b: Int64; const zero_text: AnsiString; zero_status: LongInt): Int64;
function Order_signed(a, b: Int64): LongInt;
function Order_unsigned(a, b: Int64): LongInt;
procedure Print_signed(value: Int64);
procedure Print_signed_newline(value: Int64);
procedure Print_unsigned(value: Int64);
procedure Print_unsigned_newline(value: Int64);

implementation

var
  depth: Int64;

procedure Diagnostic_text(const text: AnsiString);
begin
  Flush(Output);
  Write(StdErr, text);
end;

procedure Diagnostic_signed(value: Int64);
begin
  Flush(Output);
  Write(StdErr, value);
end;

procedure Diagnostic_unsigned(value: Int64);
begin
  Flush(Output);
  Write(StdErr, QWord(value));
end;

procedure Diagnostic_end(status: LongInt);
begin
  Flush(Output);
  Flush(StdErr);
  Halt(status);
end;

procedure Trap(const text: AnsiString; status: LongInt);
begin
  Diagnostic_text(text);
  Diagnostic_end(status);
end;

procedure Enter_call(limit: Int64; const text: AnsiString; status: LongInt);
begin
  Inc(depth);
  if depth > limit then Trap(text, status);
end;

procedure Leave_call;
begin
  Dec(depth);
end;

function Narrow(value, least, largest: Int64; const text: AnsiString; status: LongInt): Int64;
begin
  if (value < least) or (value > largest) then Trap(text, status);
  Result := value;
end;

function Add_narrow(a, b, least, largest: Int64; const text: AnsiString; status: LongInt): Int64;
begin
  Result := Narrow(a + b, least, largest, text, status);
end;

function Add_i64(a, b: Int64; const text: AnsiString; status: LongInt): Int64;
begin
  Result := a + b;
  if ((a xor Result) and (b xor Result)) < 0 then Trap(text, status);
end;

function Add_u64(a, b: Int64; const text: AnsiString; status: LongInt): Int64;
begin
  Result := a + b;
  if QWord(Result) < QWord(a) then Trap(text, status);
end;

function Subtract_narrow(a, b, least, largest: Int64; const text: AnsiString; status: LongInt): Int64;
begin
  Result := Narrow(a - b, least, largest, text, status);
end;

function Subtract_i64(a, b: Int64; const text: AnsiString; status: LongInt): Int64;
begin
  Result := a - b;
  if ((a xor b) and (a xor Result)) < 0 then Trap(text, status);
end;

function Subtract_u64(a, b: Int64; const text: AnsiString; status: LongInt): Int64;
begin
  if QWord(a) < QWord(b) then Trap(text, status);
  Result := a - b;
end;

function Multiply_narrow(a, b, least, largest: Int64; const text: AnsiString; status: LongInt): Int64;
begin
  Result := Narrow(a * b, least, largest, text, status);
end;

function Multiply_i64(a, b: Int64; const text: AnsiString; status: LongInt): Int64;
var
  wrapped: Boolean;
begin
  Result := a * b;
  if b = -1 then wrapped := a = Low(Int64)
  else if b = 0 then wrapped := False
  else wrapped := (Result div b) <> a;
  if wrapped then Trap(text, status);
end;

function Multiply_u64(a, b: Int64; const text: AnsiString; status: LongInt): Int64;
begin
  Result := Int64(QWord(a) * QWord(b));
  if (b <> 0) and ((QWord(Result) div QWord(b)) <> QWord(a)) then Trap(text, status);
end;

function Divide_signed(a, b, least: Int64; const overflow_text: AnsiString; overflow_status: LongInt; const zero_text: AnsiString; zero_status: LongInt): Int64;
begin
  if b = 0 then Trap(zero_text, zero_status);
  if b = -1 then begin
    if a = least then Trap(overflow_text, overflow_status);
    Result := -a;
  end else
    Result := a div b;
end;

function Divide_unsigned(a, b: Int64; const zero_text: AnsiString; zero_status: LongInt): Int64;
begin
  if b = 0 then Trap(zero_text, zero_status);
  Result := Int64(QWord(a) div QWord(b));
end;

function Remainder_signed(a, b: Int64; const zero_text: AnsiString; zero_status: LongInt): Int64;
begin
  if b = 0 then Trap(zero_text, zero_status);
  if b = -1 then Result := 0
  else Result := a mod b;
end;

function Remainder_unsigned(a, b: Int64; const zero_text: AnsiString; zero_status: LongInt): Int64;
begin
  if b = 0 then Trap(zero_text, zero_status);
  Result := Int64(QWord(a) mod QWord(b));
end;

function Order_signed(a, b: Int64): LongInt;
begin
  if a < b then Result := -1
  else if a > b then Result := 1
  else Result := 0;
end;

function Order_unsigned(a, b: Int64): LongInt;
begin
  if QWord(a) < QWord(b) then Result := -1
  else if QWord(a) > QWord(b) then Result := 1
  else Result := 0;
end;

procedure Print_signed(value: Int64);
begin
  Write(Output, value);
end;

procedure Print_signed_newline(value: Int64);
begin
  WriteLn(Output, value);
end;

procedure Print_unsigned(value: Int64);
begin
  Write(Output, QWord(value));
end;

procedure Print_unsigned_newline(value: Int64);
begin
  WriteLn(Output, QWord(value));
end;

end.
